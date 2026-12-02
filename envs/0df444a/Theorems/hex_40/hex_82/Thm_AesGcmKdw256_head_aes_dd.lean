-- Prove2me | Theorems.hex_40.hex_82.Thm_AesGcmKdw256_head_aes_dd
-- name    : AesGcmKdw256.head_aes_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:36:26.551157+00:00
-- url     : https://prove2.me/theorems/4082363f-e198-4697-a4f4-e9fca4cc3b4c
-- title:
--   AesGcmKdw256.head_aes_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256`, with `open AesGcmKdw`, `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197`, `open _root_.AesGcmKdw256.HeadSeg in`):
--
--   ```lean
--   theorem head_aes_dd (s : State) :
--       let s' := runI iHead s
--       s'.vregs.regs 0#5 = aese (rk s 13) (wst (rk s) (hcb s 0) 13) ∧
--       s'.vregs.regs 1#5 = aese (rk s 13) (wst (rk s) (hcb s 1) 13) ∧
--       s'.vregs.regs 2#5 = aese (rk s 13) (wst (rk s) (hcb s 2) 13) ∧
--       s'.vregs.regs 3#5 = aese (rk s 13) (wst (rk s) (hcb s 3) 13) ∧
--       s'.vregs.regs 4#5 = aese (rk s 13) (wst (rk s) (hcb s 4) 13) ∧
--       s'.vregs.regs 5#5 = aese (rk s 13) (wst (rk s) (hcb s 5) 13) ∧
--       s'.vregs.regs 6#5 = aese (rk s 13) (wst (rk s) (hcb s 6) 13) ∧
--       s'.vregs.regs 7#5 = aese (rk s 13) (wst (rk s) (hcb s 7) 13)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw.aese`, `AesGcmKdw.runI`, `AesGcmKdw256.hcb`, `AesGcmKdw256.iHead`, `AesGcmKdw256.rk` and `AesGcmKdw256.wst` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proof of `AesGcmKdw256.front_run_dd` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ac.hex_4e.Def_KdwD000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open _root_.AesGcmKdw256.HeadSeg in
theorem head_aes_dd (s : State) :
    let s' := runI iHead s
    s'.vregs.regs 0#5 = aese (rk s 13) (wst (rk s) (hcb s 0) 13) ∧
    s'.vregs.regs 1#5 = aese (rk s 13) (wst (rk s) (hcb s 1) 13) ∧
    s'.vregs.regs 2#5 = aese (rk s 13) (wst (rk s) (hcb s 2) 13) ∧
    s'.vregs.regs 3#5 = aese (rk s 13) (wst (rk s) (hcb s 3) 13) ∧
    s'.vregs.regs 4#5 = aese (rk s 13) (wst (rk s) (hcb s 4) 13) ∧
    s'.vregs.regs 5#5 = aese (rk s 13) (wst (rk s) (hcb s 5) 13) ∧
    s'.vregs.regs 6#5 = aese (rk s 13) (wst (rk s) (hcb s 6) 13) ∧
    s'.vregs.regs 7#5 = aese (rk s 13) (wst (rk s) (hcb s 7) 13) := by
  sorry

end AesGcmKdw256
end
