-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeightKernel.unif_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:54.597613+00:00
-- url     : https://prove2.me/submissions/d3134588-0ba1-4398-a7a8-3fd5f4590187

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_67.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOneAddSq
import Theorems.hex_6c.hex_8e.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_summable_one_add_sq
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open Complex MeasureTheory Filter Asymptotics
open scoped FourierTransform Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightKernel
namespace GlobalTheory.CompanionTheory.HalfWeightKernel
theorem _root_.solution {σ : ℝ} (hσ : 1 < σ) {y : ℝ} (hy : 0 < y) :
    ∃ g : ℤ → ℝ, Summable g ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ j : ℤ,
      (y ^ 2 + (r - j) ^ 2) ^ (-σ / 2) ≤ g j := by
  obtain ⟨c, hc0, hc1, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ y ^ 2 / 3 ∧ c ≤ 1 / 2 :=
    ⟨min (y ^ 2 / 3) (1 / 2), lt_min (by positivity) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  refine ⟨fun j => c ^ (-σ / 2) * (1 + (j : ℝ) ^ 2) ^ (-σ / 2),
    (summable_one_add_sq hσ).mul_left _, ?_⟩
  intro r h0 h1 j
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hj : (j : ℝ) ^ 2 ≤ 2 * (r - j) ^ 2 + 2 := by nlinarith [sq_nonneg (2 * r - j)]
  have hle : c * (1 + (j : ℝ) ^ 2) ≤ y ^ 2 + (r - j) ^ 2 := by
    have h3 : c * (1 + (j : ℝ) ^ 2) ≤ c * (3 + 2 * (r - j) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0.le
    nlinarith [mul_le_mul_of_nonneg_right hc2 (sq_nonneg (r - (j : ℝ)))]
  show _ ≤ c ^ (-σ / 2) * (1 + (j : ℝ) ^ 2) ^ (-σ / 2)
  rw [← Real.mul_rpow hc0.le (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
end GlobalTheory.CompanionTheory.HalfWeightKernel
