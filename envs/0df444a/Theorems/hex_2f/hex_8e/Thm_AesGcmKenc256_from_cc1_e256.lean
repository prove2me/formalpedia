-- Prove2me | Theorems.hex_2f.hex_8e.Thm_AesGcmKenc256_from_cc1_e256
-- name    : AesGcmKenc256.from_cc1_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:34.091221+00:00
-- url     : https://prove2.me/theorems/2f8e4f9f-5701-5715-962b-9a84eca58312
-- title:
--   AesGcmKenc256.from_cc1_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem from_cc1_e256 (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
--       {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
--       (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
--       (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
--       (houtR : Rd m0 g.out (16 * g.N))
--       {k : Nat} {s : State} (C : CC pl ex g m0 k 1 s) (hpc : s.pc = pl.base + BitVec.ofNat 64 52240)
--       (hr : g.N - k ≤ 7) : Reach (P pl ex) s (AtEnd pl ex g m0 ivP R)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.P`, `AesGcmFw.Reach`, `AesGcmKenc256.AtEnd`, `AesGcmKenc256.CC`, `AesGcmKenc256.LG`, `AesGcmKenc256.Layout`, `AesGcmKenc256.MEnv`, `AesGcmKenc256.REnv` and `AesGcmKenc256.Rd` (definitions bundle `Ke256B000` of this split).
--
--   **Used by.** The proof of `AesGcmKenc256.tail_run_fix_e256` of this split imports it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_b6.hex_88.Def_Ke256B000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem from_cc1_e256 (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    {k : Nat} {s : State} (C : CC pl ex g m0 k 1 s) (hpc : s.pc = pl.base + BitVec.ofNat 64 52240)
    (hr : g.N - k ≤ 7) : Reach (P pl ex) s (AtEnd pl ex g m0 ivP R) := by
  sorry

end

end AesGcmKenc256
end
