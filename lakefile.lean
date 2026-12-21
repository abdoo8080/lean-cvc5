import Lake

open Lake DSL System

package cvc5 where
  preferReleaseBuild := true

def Lake.unzip (file : FilePath) (dir : FilePath) : LogIO PUnit := do
  IO.FS.createDirAll dir
  proc (quiet := true) {
    cmd := "unzip"
    args := #["-d", dir.toString, file.toString]
  }

def uncompress (file : FilePath) (dir : FilePath) : LogIO PUnit := do
  if Platform.isWindows || Platform.isOSX then
    untar file dir
  else
    unzip file dir

def cvc5.url := "https://github.com/abdoo8080/cvc5/releases/download"

def cvc5.version := "cvc5-1.3.2"

def cvc5.os :=
  if Platform.isWindows then "Win64"
  else if Platform.isOSX then "macOS"
  else "Linux"

def cvc5.arch :=
  if Platform.target.startsWith "x86_64" then "x86_64"
  else "arm64"

def cvc5.target := s!"{os}-{arch}-static"

open IO.Process in
def generateEnums (cppDir : FilePath) (pkg : NPackage __name__) : IO Unit := do
  let { exitCode, stdout, stderr } ← output {
    cmd := "lean"
    args := #[
      "--run", (pkg.srcDir / "PreBuild.lean").toString,
      -- arguments for `PreBuild.lean` binary: C++ source dir and lean target dir
      cppDir.toString, (pkg.srcDir / "cvc5").toString
    ]
  }
  if 0 < exitCode then
    throw <| .userError s!"C++ to Lean `enum` translation failed with exit code `{exitCode}`:\n\n\
```stdout
{stdout}
```

```stderr
{stderr}
```\
    "

/--
- download cvc5 release files;
- generate/update lean-enumerations.
-/
target cvc5Enums pkg : Unit := do
  let traceFile := pkg.buildDir / "cvc5Enums.trace"
  let cvc5Dir := pkg.dir / s!"cvc5-{cvc5.target}"
  let zipPath := cvc5Dir.addExtension "zip"
  let url := s!"{cvc5.url}/{cvc5.version}/cvc5-{cvc5.target}.zip"
  addPureTrace #["url"] url
  -- NOTE: it is intentional that we RUN the job in the "computing build
  -- jobs" phase, since otherwise we run into a potential race condition due
  -- to the expected `input_file`s not actually existing.
  return pure <| ← buildUnlessUpToDate traceFile (← getTrace) traceFile do
    download url zipPath
    if ← cvc5Dir.pathExists then
      IO.FS.removeDirAll cvc5Dir
    uncompress zipPath pkg.dir
    IO.FS.removeFile zipPath
    let includeDir := (cvc5Dir / "include" / "cvc5")
    generateEnums includeDir pkg

input_file ffi.cpp where
  path := "ffi" / "ffi.cpp"
  text := true

target ffi.o pkg : FilePath := do
  Job.nop.bindM $ fun _ => pkg.afterBuildCacheAsync do
    let srcJob ← ffi.cpp.fetch
    let oFile := pkg.buildDir / "ffi" / "ffi.o"
    let flags := #[
      "-std=c++17",
      "-stdlib=libc++",
      "-DCVC5_STATIC_DEFINE",
      "-DLEAN_EXPORTING",
      "-I", (← getLeanIncludeDir).toString,
      "-I", (pkg.dir / s!"cvc5-{cvc5.target}" / "include").toString,
      "-fPIC"
    ]
    let compiler := if Platform.isWindows then "cc" else "clang"
    buildO (compiler := compiler) oFile srcJob flags

input_file libcadical where
  path := s!"cvc5-{cvc5.target}" / "lib" / nameToStaticLib "cadical" true

input_file libcvc5 where
  path := s!"cvc5-{cvc5.target}" / "lib" / nameToStaticLib "cvc5" true

input_file libcvc5parser where
  path := s!"cvc5-{cvc5.target}" / "lib" / nameToStaticLib "cvc5parser" true

input_file libgmp where
  path := s!"cvc5-{cvc5.target}" / "lib" / nameToStaticLib "gmp" true

input_file libgmpxx where
  path := s!"cvc5-{cvc5.target}" / "lib" / nameToStaticLib "gmpxx" true

input_file libpicpoly where
  path := s!"cvc5-{cvc5.target}" / "lib" / nameToStaticLib "picpoly" true

input_file libpicpolyxx where
  path := s!"cvc5-{cvc5.target}" / "lib" / nameToStaticLib "picpolyxx" true

def libs : Array (Target FilePath) :=
  if Platform.isWindows then
    #[ffi.o, libcadical, libcvc5, libcvc5parser, libgmp, libpicpoly, libpicpolyxx]
  else
    #[ffi.o, libcadical, libcvc5, libcvc5parser, libgmp, libgmpxx, libpicpoly, libpicpolyxx]

@[default_target]
lean_lib cvc5 where
  precompileModules := true
  needs := #[cvc5Enums]
  moreLinkObjs := libs

@[test_driver]
lean_lib cvc5Test where
  globs := #[Glob.submodules `cvc5Test]

/-- `lake script run leakCheck [iterations]`: run `scripts/LeakCheck.lean` (see there) with this
package's native code loaded; `lake build` first. It is not an executable: from Lean v4.37.0,
executables link Lean's own CaDiCaL, whose symbols clash with those of the CaDiCaL in cvc5's static
libraries. -/
script leakCheck args do
  let pkg ← getRootPackage
  let libDir := pkg.buildDir / "lib"
  let mut dynlibs := #[libDir / nameToSharedLib "cvc5_cvc5"]
  for entry in ← (libDir / "lean").readDir do
    if entry.fileName.startsWith "cvc5_cvc5" && entry.path.extension == some sharedLibExt then
      dynlibs := dynlibs.push entry.path
  let child ← IO.Process.spawn {
    cmd := (← getLean).toString
    args := dynlibs.map (s!"--load-dynlib={·}") ++
      #["--run", (pkg.dir / "scripts" / "LeakCheck.lean").toString] ++ args.toArray
    env := ← getAugmentedEnv
  }
  child.wait
