-- Prove2me | Theorems.hex_0c.hex_67.Thm_AesGcmKdw256_head_misc
-- name    : AesGcmKdw256.head_misc
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:46:34.770488+00:00
-- url     : https://prove2.me/theorems/0c67c960-2460-52e0-88bc-1ca052cc53b8
-- title:
--   AesGcmKdw256.head_misc (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256`, with `open AesGcmKdw`, `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`, `open _root_.AesGcmKdw256.HeadSeg in`):
--
--   ```lean
--   theorem head_misc (s : State) :
--       let s' := runI iHead s
--       s'.vregs.regs 30#5 = hctrN s 8 ∧ s'.vregs.regs 31#5 = hone ∧
--       s'.vregs.regs 28#5 = rk s 14 ∧
--       s'.vregs.regs 19#5 = AesGcmFw.rev64 (ext8 (s.mem.read128 (s.regs.regs 3#5))
--         (s.mem.read128 (s.regs.regs 3#5))) ∧ s'.mem = s.mem
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.rev64`, `AesGcmKdw.ext8`, `AesGcmKdw.runI`, `AesGcmKdw256.hctrN`, `AesGcmKdw256.hone`, `AesGcmKdw256.iHead` and `AesGcmKdw256.rk` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proof of `AesGcmKdw256.front_run` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false; after the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256
open AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open _root_.AesGcmKdw256.HeadSeg in
theorem head_misc (s : State) :
    let s' := runI iHead s
    s'.vregs.regs 30#5 = hctrN s 8 ∧ s'.vregs.regs 31#5 = hone ∧
    s'.vregs.regs 28#5 = rk s 14 ∧
    s'.vregs.regs 19#5 = AesGcmFw.rev64 (ext8 (s.mem.read128 (s.regs.regs 3#5))
      (s.mem.read128 (s.regs.regs 3#5))) ∧ s'.mem = s.mem := by
  sorry

end AesGcmKdw256
end
