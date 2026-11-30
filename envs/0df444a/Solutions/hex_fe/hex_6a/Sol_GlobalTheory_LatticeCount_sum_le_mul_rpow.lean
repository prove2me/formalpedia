-- Prove2me | solution 1 for GlobalTheory.LatticeCount.sum_le_mul_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:29:50.875989+00:00
-- url     : https://prove2.me/submissions/7f774e14-5160-4153-852d-e3d93e75a26e

import Mathlib
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumOneAddNormRpowNegLeEuclidean
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_LatticeCount_sum_mul_measure_ball_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Module
open scoped ENNReal
open GlobalTheory GlobalTheory.LatticeCount
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
namespace GlobalTheory.LatticeCount
theorem _root_.solution [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    [Nontrivial V] {s : ℝ} (hs : (finrank ℝ V : ℝ) < s) (Λ : AddSubgroup V) {r : ℝ} (hr : 0 < r)
    (hmin : ∀ x ∈ Λ, x ≠ 0 → r ≤ ‖x‖) (t : Finset ((Λ : Set V) \ {0} : Set V)) :
    ∑ x ∈ t, (1 + ‖(x : V)‖) ^ (-s) ≤
      (2 ^ s * (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-s)) ∂μ).toReal * 2 ^ finrank ℝ V /
        (μ (ball 0 1)).toReal) * r ^ (-(finrank ℝ V : ℝ)) := by
  have hD0 : (0 : ℝ) ≤ finrank ℝ V := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := by linarith
  have hI : ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-s)) ∂μ < ∞ := finite_integral_one_add_norm hs
  have hB0 : 0 < μ (ball (0 : V) 1) := measure_ball_pos μ 0 one_pos
  have hBt : μ (ball (0 : V) 1) < ∞ := measure_ball_lt_top
  have hBpos : 0 < (μ (ball (0 : V) 1)).toReal := ENNReal.toReal_pos hB0.ne' hBt.ne
  have h2 := sum_mul_measure_ball_le μ hs0 Λ hr hmin t
  rw [Measure.addHaar_ball μ 0 (by positivity : (0 : ℝ) ≤ r / 2),
    ← ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity)] at h2
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI.ne) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Finset.sum_nonneg (fun x _ => by positivity)),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h3
  have e : 2 ^ s * (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-s)) ∂μ).toReal * 2 ^ finrank ℝ V /
        (μ (ball 0 1)).toReal * r ^ (-(finrank ℝ V : ℝ)) =
      (2 ^ s * (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-s)) ∂μ).toReal) /
        ((r / 2) ^ finrank ℝ V * (μ (ball 0 1)).toReal) := by
    rw [Real.rpow_neg hr.le, Real.rpow_natCast, div_pow]
    field_simp
  rw [e, le_div_iff₀ (mul_pos (pow_pos (by positivity) _) hBpos)]
  linarith [h3]
end GlobalTheory.LatticeCount
