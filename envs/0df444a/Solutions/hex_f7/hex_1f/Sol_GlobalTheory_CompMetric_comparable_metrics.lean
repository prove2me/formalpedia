-- Prove2me | solution 1 for GlobalTheory.CompMetric.comparable_metrics
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:53:21.230817+00:00
-- url     : https://prove2.me/submissions/250bf4d2-4458-469b-b6b7-a3f2f2a9f8c3

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_StarInvMulVecDotProductMulVecInvMulVec
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Theorems.hex_a5.hex_3e.Thm_GlobalTheory_CompMetric_inv_sub_posSemidef
import Theorems.hex_62.hex_b4.Thm_GlobalTheory_CompMetric_det_re_le_of_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder Matrix MatrixOrder
open GlobalTheory GlobalTheory.CompMetric
namespace GlobalTheory.CompMetric
theorem _root_.solution : ∀ (n : ℕ) (G G₀ : Matrix (Fin n) (Fin n) ℂ) (m : ℝ), 1 ≤ m → G.PosDef → G₀.PosDef → (((m : ℂ) • G₀) - G).PosSemidef → (((m : ℂ) • G) - G₀).PosSemidef → (((m : ℂ) • G₀⁻¹) - G⁻¹).PosSemidef ∧ (((m : ℂ) • G⁻¹) - G₀⁻¹).PosSemidef ∧ ∀ (k : ℕ) (P : Matrix (Fin n) (Fin k) ℂ), (P.conjTranspose * G * P).det.re ≤ m ^ k * (P.conjTranspose * G₀ * P).det.re ∧ (P.conjTranspose * G₀ * P).det.re ≤ m ^ k * (P.conjTranspose * G * P).det.re := by
  intro n G G₀ m hm hG hG₀ h1 h2
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le one_pos hm
  exact ⟨inv_sub_posSemidef hm0 hG₀ hG h2, inv_sub_posSemidef hm0 hG hG₀ h1,
    fun k P => ⟨det_re_le_of_sub hm0.le hG h1 P, det_re_le_of_sub hm0.le hG₀ h2 P⟩⟩
end GlobalTheory.CompMetric
