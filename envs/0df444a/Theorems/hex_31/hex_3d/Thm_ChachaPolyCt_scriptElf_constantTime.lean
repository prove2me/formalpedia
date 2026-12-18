-- Prove2me | Theorems.hex_31.hex_3d.Thm_ChachaPolyCt_scriptElf_constantTime
-- name    : ChachaPolyCt.scriptElf_constantTime
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T15:38:23.972797+00:00
-- url     : https://prove2.me/theorems/313d2b90-11b8-5a5d-9755-9e334199fd0f
-- title:
--   The script driver of BoringSSL's ChaCha20-Poly1305 API runs in constant time (ElfConstantTime) for every script
-- statement:
--   The driver's header comment (`driver/script.c`, lines 1–6) states what is public and what is secret: “… executes a PUBLIC script of BoringSSL EVP_AEAD calls given on argv, reading every SECRET (keys, nonces, AD, inputs, tags) from stdin in script order, and covering every public function of the ChaCha20-Poly1305 / XChaCha20-Poly1305 AEAD API. No fixed caps: buffers are malloc'd per call at the sizes the script names, and the context table grows on the heap; the only bound is memory (the statement's `pre` bounds it by a function of the public script).”
--
--   `Goal` (bundle `ChachaPolyCt_Goal`) is the conjunction of three claims:
--   - a deterministic Linux kernel exists: some `k` satisfies `KernelOk` (bundle `ChachaPolyCt_Calls`), every transition of upstream's `Syscall.standard`, with `mmap`/`mremap` placements depending only on the call's registers, the address-space layout, the physical budget and the process status;
--   - for every such `k`, upstream's trusted `ElfConstantTime scriptElf ctPre ctPub (kernelProgram k)`: every input meeting `ctPre` runs to its end without fault, getting stuck, running out of memory or diverging, and any two inputs meeting `ctPre` with the same public view `ctPub` produce constant-time equivalent effect traces (no variable-time event, equal projections: program counters, memory addresses, operands of data-dependent-timing instructions, system calls with written byte values erased);
--   - every script `args` meeting `ScriptFits` is `argv.tail` of some input meeting `ctPre`.
--
--   `ctPub` is all of the input except the contents of standard input (command line, environment, file name, files, kernel initialization, the length of standard input), plus the verdict of each authenticating call of the script. `ctPre` asks that the input be valid for Linux `execve` (upstream's `ProcessInputs.Valid`), that the loader accept it (the image `scriptImg`, which statement [`scriptElf_parse`](https://prove2.me/theorems/6f6c4297-cde4-57f5-b86c-e300efa02af0) shows is what `ElfImage.parse scriptElf` gives, so it is the image `ElfConstantTime` loads), and that physical memory, address space and stack cover the script's budget, computed from the script alone. The bundle note `ChachaPolyCt_Goal` gives the details.
-- source:
--   google-deepmind/code-verification, arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaef/arm64-semantics), ElfConstantTime (Arm64/Trusted/Process/Effects.lean) for the driver over every script

import Definitions.hex_48.hex_b0.Def_ChachaPolyCt_Goal

open ChachaPolyCt

theorem ChachaPolyCt.scriptElf_constantTime :
    Goal := by
  sorry
