/-
Copyright (c) 2023-2024 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import cvc5

/-! # Memory growth over repeated queries, each with its own term manager

`lake script run leakCheck [iterations]` runs a query the way lean-smt's `smt` tactic does (a fresh
term manager and solver, proof production on, a proof requested) `iterations` times (default 1000),
and prints the resident set size as it goes. With every object freed once unreachable, the RSS
levels off; a leak shows as steady growth per iteration. Not part of the tests: it takes a while,
and RSS depends on the allocator.
-/

open cvc5

def rssKiB : IO Nat := do
  let out ← IO.Process.output { cmd := "ps", args := #["-o", "rss=", "-p", toString (← IO.Process.getPID)] }
  return (String.ofList (out.stdout.toList.filter Char.isDigit)).toNat!

/-- One query: `x = y`, `f x > f y`, and some arithmetic, unsatisfiable; returns the size of the
proof's top-level conclusion, so that the proof is used. -/
def query (k : Nat) : Env Nat := do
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
  for i in [0:20] do
    let c ← tm.mkInteger (k + i)
    tm.mkTerm .GEQ #[← tm.mkTerm .ADD #[fx, c], c] >>= solver.assertFormula
  tm.mkTerm .EQUAL #[x, y] >>= solver.assertFormula
  tm.mkTerm .GT #[fx, fy] >>= solver.assertFormula
  let res ← solver.checkSat
  if ¬ res.isUnsat then throw (.error "expected unsat")
  let proofs ← solver.getProof
  return proofs.foldl (fun n p => n + p.getResult.toString.length) 0

def main (args : List String) : IO UInt32 := do
  let n := (args.head? >>= String.toNat?).getD 1000
  let r₀ ← rssKiB
  IO.println s!"iteration 0: RSS {r₀ / 1024} MiB"
  let mut mid := r₀
  for k in [1:n+1] do
    match ← (query k).run with
    | .ok _ => pure ()
    | .error e => IO.eprintln s!"query {k} failed: {e}"; return 1
    if k == n / 2 then mid ← rssKiB
    if k % (max 1 (n / 10)) == 0 then
      IO.println s!"iteration {k}: RSS {(← rssKiB) / 1024} MiB"
  let r ← rssKiB
  let perIter := (Float.ofNat r - Float.ofNat mid) / Float.ofNat (n - n / 2)
  IO.println s!"growth over the second half: {perIter} KiB/iteration"
  return 0
