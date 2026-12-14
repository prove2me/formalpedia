-- Prove2me | solution 1 for GlobalTheory.SchwartzBruhatMoments.one_add_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T21:05:49.370219+00:00
-- url     : https://prove2.me/submissions/0183cd8d-c2a0-4259-8099-9ad7c1e8e2a1

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_18.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddPowLe
import Definitions.hex_5e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchwartzBruhatIntegrableMoments
import Theorems.hex_f7.hex_6c.Thm_GlobalTheory_OneAddPowBound_one_add_pow_le
import Theorems.hex_46.hex_5d.Thm_GroundTheory_Automorphic_LineKernel_one_add_pow_le
import Theorems.hex_87.hex_a0.Thm_ZetaZeros_D_EllReg_one_add_pow_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GroundTheory.Automorphic.GJMatrix GlobalTheory.ThetaPoisson
open scoped Classical
open GlobalTheory GlobalTheory.SchwartzBruhatMoments
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m : ℕ}
theorem solution {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : (1 + t) ^ k ≤ 2 ^ k * (1 + t ^ k) := by
  have h1 : 1 + t ≤ 2 * max 1 t := by
    rcases _root_.le_total 1 t with h | h
    · rw [_root_.max_eq_right h]; linarith
    · rw [_root_.max_eq_left h]; linarith
  have h2 : (max 1 t) ^ k ≤ 1 + t ^ k := by
    rcases _root_.le_total 1 t with h | h
    · rw [_root_.max_eq_right h]; linarith
    · rw [_root_.max_eq_left h, _root_.one_pow]; linarith [_root_.pow_nonneg ht k]
  calc (1 + t) ^ k ≤ (2 * max 1 t) ^ k := _root_.pow_le_pow_left₀ (by linarith) h1 k
    _ = 2 ^ k * (max 1 t) ^ k := _root_.mul_pow _ _ _
    _ ≤ 2 ^ k * (1 + t ^ k) := _root_.mul_le_mul_of_nonneg_left h2 (by positivity)
