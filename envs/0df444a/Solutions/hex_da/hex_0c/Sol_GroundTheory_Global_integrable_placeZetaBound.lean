-- Prove2me | solution 1 for GroundTheory.Global.integrable_placeZetaBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:00:04.928188+00:00
-- url     : https://prove2.me/submissions/0ddb3c4c-a041-49fa-8d2d-86ca6d280512

import Mathlib
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Theorems.hex_e5.hex_c9.Thm_GroundTheory_Global_one_le_mult
import Theorems.hex_b7.hex_17.Thm_GroundTheory_Global_mult_le_two
import Theorems.hex_76.hex_36.Thm_GroundTheory_Global_lintegral_one_add_norm_rpow_neg_lt_top
import Theorems.hex_43.hex_e8.Thm_GroundTheory_Global_lintegral_unitsMeasure_le
import Theorems.hex_c4.hex_20.Thm_GroundTheory_Global_continuous_placeZetaBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
open GroundTheory GroundTheory.Global
noncomputable section
open InfinitePlace InfinitePlace.Completion
variable {K : Type*} [Field K]
namespace GroundTheory.Global
theorem _root_.solution (w : InfinitePlace K) {σ : ℝ} (hσ : 1 ≤ σ) {k : ℕ}
    (hk : 2 * σ + 2 < k) : Integrable (placeZetaBound w σ k) (infinitePlaceUnitsMeasure w) := by
  have hG := continuous_placeZetaBound w (by linarith : (0 : ℝ) ≤ σ) k
  refine ⟨(hG.comp Units.continuous_val).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z ↦ by
    unfold placeZetaBound; positivity)]
  refine (lintegral_unitsMeasure_le (infinitePlaceMeasure w) w.mult
    (g := fun z ↦ ENNReal.ofReal (‖z‖ ^ ((w.mult : ℝ) * σ) / (1 + ‖z‖) ^ k))
    (ENNReal.measurable_ofReal.comp hG.measurable)).trans_lt ?_
  refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_)
    (lintegral_one_add_norm_rpow_neg_lt_top w (r := k - 2 * σ) (by linarith))
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm1 := one_le_mult w
  have hm2 := mult_le_two w
  set t := ‖z‖
  have ht : 0 ≤ t := norm_nonneg _
  have ha : 1 ≤ 1 + t := by linarith
  have hapos : 0 < 1 + t := by linarith
  rcases ht.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by positivity), zero_div, mul_zero]
    positivity
  · have e1 : (t ^ w.mult)⁻¹ * (t ^ ((w.mult : ℝ) * σ) / (1 + t) ^ k) =
        t ^ ((w.mult : ℝ) * σ - w.mult) * ((1 + t) ^ (k : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast t w.mult, ← Real.rpow_natCast (1 + t) k, Real.rpow_sub hpos,
        div_eq_mul_inv, div_eq_mul_inv]
      ring
    have e2 : (1 + t) ^ (-((k : ℝ) - 2 * σ)) = (1 + t) ^ (2 * σ) * ((1 + t) ^ (k : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hapos.le, ← Real.rpow_add hapos]
      congr 1
      ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc t ^ ((w.mult : ℝ) * σ - w.mult) ≤ (1 + t) ^ ((w.mult : ℝ) * σ - w.mult) :=
          Real.rpow_le_rpow ht (by linarith) (by nlinarith)
      _ ≤ (1 + t) ^ (2 * σ) := Real.rpow_le_rpow_of_exponent_le ha (by nlinarith)
end GroundTheory.Global
