-- Prove2me | solution 1 for CompanionTheory.Lime.T3.int_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:31:51.346731+00:00
-- url     : https://prove2.me/submissions/5ac51666-8fad-46a8-8c61-8826fb937f16

import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_ab.hex_b4.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OneLeHsG
import Theorems.hex_c2.hex_e2.Thm_CompanionTheory_Lime_T3_vol_ratio
import Theorems.hex_77.hex_a0.Thm_CompanionTheory_Lime_T3_one_le_hsG
import Theorems.hex_9d.hex_da.Thm_Formalism_REAL_continuous_coeMatrix
import Theorems.hex_d0.hex_2b.Thm_Formalism_REAL_continuous_hs_real_place_taylor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Formalism.REAL
open scoped ENNReal
noncomputable section
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
namespace CompanionTheory.Lime.T3
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (ε : Fin n → Bool) (μ : Measure (UJ ε)) [SFinite μ] [μ.IsMulLeftInvariant]
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) {A : ℕ} (hA : 2 * n ^ 2 + 1 ≤ A) :
    ∫⁻ g, ENNReal.ofReal ((Real.sqrt (hsG g))⁻¹ ^ A) ∂μ ≤
      ENNReal.ofReal (2 * (8 * n * (Real.sqrt n + 1) / δ) ^ (2 * n ^ 2)) * μ (nearSet ε δ) := by
  set c : ℝ := 8 * n * (Real.sqrt n + 1) / δ with hc
  have hc0 : 0 ≤ c := by positivity
  let S : ℕ → Set (UJ ε) := fun j => {g | hsG g ≤ ((2 : ℝ) ^ (j + 1)) ^ 2}
  have hSm : ∀ j, MeasurableSet (S j) := fun j =>
    (isClosed_le (continuous_hs_real_place_taylor.comp (continuous_coeMatrix ε)) continuous_const).measurableSet
  have hpt : ∀ g : UJ ε, ENNReal.ofReal ((Real.sqrt (hsG g))⁻¹ ^ A) ≤
      ∑' j, (S j).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ A)) g := by
    intro g
    have h1 : 1 ≤ Real.sqrt (hsG g) := Real.one_le_sqrt.2 (one_le_hsG hn g)
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
    refine le_trans ?_ (ENNReal.le_tsum j)
    have hmem : g ∈ S j := by
      show hsG g ≤ _
      rw [← Real.sq_sqrt (le_trans zero_le_one (one_le_hsG hn g))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hj2.le 2
    rw [Set.indicator_of_mem hmem]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hj1) A)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_tsum fun j => (measurable_const.indicator (hSm j)).aemeasurable]
  have hterm : ∀ j, ∫⁻ g, (S j).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ A)) g ∂μ ≤
      ENNReal.ofReal (c ^ (2 * n ^ 2) * (1 / 2) ^ j) * μ (nearSet ε δ) := by
    intro j
    rw [lintegral_indicator_const (hSm j)]
    refine (mul_le_mul_right (vol_ratio hn ε μ hδ hδ2 (by positivity)) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have e : 4 * n * (Real.sqrt n + 1) * (2 : ℝ) ^ (j + 1) / δ = c * 2 ^ j := by rw [hc]; ring
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h3 : ((2 : ℝ) ^ j)⁻¹ ^ A ≤ ((2 : ℝ) ^ j)⁻¹ ^ (2 * n ^ 2 + 1) :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ h2) hA
    have h4 : ((2 : ℝ) ^ j)⁻¹ ^ (2 * n ^ 2 + 1) * (c * 2 ^ j) ^ (2 * n ^ 2) = c ^ (2 * n ^ 2) * (1 / 2) ^ j := by
      rw [mul_pow, pow_succ, inv_pow, one_div, inv_pow]
      field_simp
    rw [e, ← h4]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  refine (ENNReal.tsum_le_tsum hterm).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
    (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two, mul_comm (c ^ _)]
end CompanionTheory.Lime.T3
