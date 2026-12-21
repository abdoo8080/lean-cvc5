/-
Copyright (c) 2023-2024 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import cvc5Test.Init

/-! # Objects outliving the term manager and solver they were created with

Every object holds a reference to its term manager, so objects returned out of the scope of the
term manager (and solver) that created them stay usable. Each helper below creates its own term
manager, which nothing but the returned objects references once it returns. Run under a checking
allocator (e.g. macOS Guard Malloc) to catch an object outliving the term manager it points into.
-/

namespace cvc5.Test

/-- Terms and sorts of a term manager that is no longer referenced but through them. -/
def termsOfFreshTm : Env (Array Term × cvc5.Sort) := do
  let tm ← TermManager.new
  let int ← tm.getIntegerSort
  let x ← tm.mkConst int "x"
  let y ← tm.mkConst int "y"
  let sum ← tm.mkTerm .ADD #[x, y]
  let eq ← tm.mkTerm .EQUAL #[sum, x]
  return (#[x, sum, eq], int)

test![TestLifetime, termsOutliveTermManager] do
  let (ts, int) ← termsOfFreshTm
  assertEq ts.size 3
  assertEq ts[1]!.getKind.toOption (some .ADD)
  assertEq ts[1]!.getNumChildren 2
  assertEq ts[2]!.toString "(= (+ x y) x)"
  assertEq (← ts[0]!.getSort) int
  assertTrue int.isInteger

/-- A proof, from a solver and term manager that are no longer referenced but through it. -/
def proofOfFreshSolver : Env Proof := do
  let tm ← TermManager.new
  let solver ← Solver.new tm
  solver.setOption "produce-proofs" "true"
  let u ← tm.mkUninterpretedSort "u"
  let int ← tm.getIntegerSort
  let x ← solver.declareFun "x" #[] u
  let y ← solver.declareFun "y" #[] u
  let f ← solver.declareFun "f" #[u] int
  let fx ← tm.mkTerm .APPLY_UF #[f, x]
  let fy ← tm.mkTerm .APPLY_UF #[f, y]
  tm.mkTerm .EQUAL #[x, y] >>= solver.assertFormula
  tm.mkTerm .GT #[fx, fy] >>= solver.assertFormula
  let res ← solver.checkSat
  if ¬ res.isUnsat then fail "expected unsat"
  let proofs ← solver.getProof
  if h : 0 < proofs.size then return proofs[0] else fail "expected a proof"

/-- Visits every node of `pf`, reading its rule, result and arguments. -/
partial def walkProof (pf : Proof) : IO Nat := do
  let _ := pf.getRule
  let _ := pf.getResult.toString
  for a in pf.getArguments do
    let _ := a.toString
  let mut n := 1
  for c in pf.getChildren do
    n := n + (← walkProof c)
  return n

test![TestLifetime, proofOutlivesSolver] do
  let pf ← proofOfFreshSolver
  assertEq pf.getResult.toString "(not (and (= x y) (> (f x) (f y))))"
  let n ← walkProof pf
  assertTrue (n > 1) "expected a proof with steps"

/-- A datatype, through declarations shared before being extended (the copying path of
`addSelector` and `addConstructor`). -/
def datatypeOfFreshTm : Env (cvc5.Sort × DatatypeConstructorDecl) := do
  let tm ← TermManager.new
  let int ← tm.getIntegerSort
  let consSpec₀ ← tm.mkDatatypeConstructorDecl "cons"
  -- `consSpec₀` and `dtSpec₀` stay referenced, so `addSelector` and `addConstructor` box a
  -- copy. (The copy shares cvc5's declaration, which they then extend: the originals are
  -- extended too.)
  let consSpec ← consSpec₀.addSelector "head" int
  let dtSpec₀ ← tm.mkDatatypeDecl "list"
  let dtSpec ← dtSpec₀.addConstructor consSpec
  let dtSpec ← dtSpec.addConstructor (← tm.mkDatatypeConstructorDecl "nil")
  assertFalse dtSpec₀.isNull
  return (← tm.mkDatatypeSort dtSpec, consSpec₀)

test![TestLifetime, datatypeOutlivesTermManager] do
  let (listSort, consSpec₀) ← datatypeOfFreshTm
  assertFalse consSpec₀.isNull
  let d ← listSort.getDatatype
  assertEq d.getNumConstructors 2
  let cons ← d.getConstructor "cons"
  let head ← cons.getSelector "head"
  assertTrue (← head.getCodomainSort).isInteger
  assertOkDiscard cons.getTerm
  assertOkDiscard head.getTerm

-- Null objects have no term manager.
test![TestLifetime, nullObjects] do
  assertTrue (Term.null ()).isNull
  assertTrue (cvc5.Sort.null ()).isNull
  assertTrue (DatatypeDecl.null ()).isNull

-- Terms of `tm` whose last reference is dropped by another thread, while this one keeps using
-- `tm`: their finalizers run on that thread, which must not delete them (the term manager's
-- reference counts are unsynchronized), but queue them for the thread using `tm`.
test![TestLifetime, dropOnAnotherThread] tm => do
  let int ← tm.getIntegerSort
  let mut tasks := #[]
  for round in [0:40] do
    let mut ts := #[]
    for i in [0:200] do
      ts := ts.push (← tm.mkTerm .ADD #[← tm.mkInteger (round * 200 + i), ← tm.mkConst int])
    -- `ts` is moved into the task, which drops it, and so finalizes the terms, on its thread
    tasks := tasks.push (← IO.asTask (prio := .dedicated) do
      IO.sleep 1
      return ts.size)
    -- meanwhile, keep using `tm` on this thread
    for i in [0:200] do
      let _ ← tm.mkTerm .MULT #[← tm.mkInteger i, ← tm.mkInteger (i + 1)]
  for t in tasks do
    match t.get with
    | .ok n => assertEq n 200
    | .error e => fail s!"task failed: {e}"

end cvc5.Test
