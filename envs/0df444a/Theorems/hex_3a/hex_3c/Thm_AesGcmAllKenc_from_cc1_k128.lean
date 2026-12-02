-- Prove2me | Theorems.hex_3a.hex_3c.Thm_AesGcmAllKenc_from_cc1_k128
-- name    : AesGcmAllKenc.from_cc1_k128
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:16:17.714583+00:00
-- url     : https://prove2.me/theorems/3a3c7be5-3c7f-5df2-a503-6cfb7a158a5a
-- title:
--   AesGcmAllKenc.from_cc1_k128 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 16 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem from_cc1_k128 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
--       {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
--       (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
--       (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
--       (houtR : Rd m0 g.out (16 * g.N))
--       {k : Nat} {s : State} (C : CC pl ex g m0 k 1 s) (hpc : s.pc = pl.base + BitVec.ofNat 64 35000)
--       (hr : g.N - k ≤ 7)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (AtEnd pl ex g m0 ivP R)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmAllKenc.AtEnd`, `AesGcmAllKenc.CC`, `AesGcmAllKenc.LG`, `AesGcmAllKenc.Layout`, `AesGcmAllKenc.MEnv`, `AesGcmAllKenc.REnv`, `AesGcmAllKenc.Rd` and `AesGcmAllKenc.kbits` (definitions bundle `Kd128B000` of this split).
--
--   **Used by.** The proof of `AesGcmAllKenc.tail_run_fix_k128` of this split imports it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 16 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_41.hex_77.Def_Kd128B000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AesGcmAllKenc

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem from_cc1_k128 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    {k : Nat} {s : State} (C : CC pl ex g m0 k 1 s) (hpc : s.pc = pl.base + BitVec.ofNat 64 35000)
    (hr : g.N - k ≤ 7)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (AtEnd pl ex g m0 ivP R) := by
  sorry

end

end AesGcmAllKenc
end
