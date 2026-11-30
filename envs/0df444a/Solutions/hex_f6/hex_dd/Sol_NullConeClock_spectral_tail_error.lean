-- Prove2me | solution 1 for NullConeClock.spectral_tail_error
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T21:34:17.331593+00:00
-- url     : https://prove2.me/submissions/adca1a4c-4949-442d-9d95-c463a478ae35

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_7b.hex_c6.Thm_NullConeClock_l2_distance_sq
import Theorems.hex_ac.hex_5e.Thm_ChandrasekaranNullCone_clock_distance_5_7

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace ClockBoostProof3
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem integral_sq_enorm (f : Lp ℂ 2 μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_def]
  simpa [ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := ⇑f) (p := 2) (by norm_num)).symm

theorem integral_norm_sq_real (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    (((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const 2).aestronglyMeasurable)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    integral_sq_enorm, ENNReal.toReal_pow, toReal_enorm]

end
end ClockBoostProof3

open ClockBoostProof3

theorem solution {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x)
    {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (ω cut : Lp ℂ 2 μ) (unit : ‖ω‖ = 1)
    (damped : ∀ᵐ x ∂μ, cut x = ((L / (L + u x) : ℝ) : ℂ) * ω x) :
    ‖cut - ω‖ ^ 2 ≤ M / L + ∫ x in {x | M < u x}, ‖ω x‖ ^ 2 ∂μ := by
  classical
  have normalized : (∫ x, ‖ω x‖ ^ 2 ∂μ) = 1 := by rw [integral_norm_sq_real, unit, one_pow]
  have dist_eq : (∫ x, ‖ω x - ((L / (L + u x) : ℝ) : ℂ) * ω x‖ ^ 2 ∂μ) = ‖cut - ω‖ ^ 2 := by
    rw [norm_sub_rev cut ω, NullConeClock.l2_distance_sq]
    exact integral_congr_ae (damped.mono fun x hx =>
      congrArg (fun z : ℂ => ‖ω x - z‖ ^ 2) hx.symm)
  obtain ⟨distance, defect⟩ := ChandrasekaranNullCone.clock_distance_5_7 μ u hu hu0 L hL ω
    (Lp.memLp ω) normalized
  have comparison := distance.trans_eq defect
  rw [dist_eq] at comparison
  apply comparison.trans
  let tail := {x | M < u x}
  have ht : MeasurableSet tail := measurableSet_lt measurable_const hu
  have base : Integrable (fun x => ‖ω x‖ ^ 2) μ := (Lp.memLp ω).integrable_norm_pow two_ne_zero
  have hsum (x : X) : 0 < L + u x := add_pos_of_pos_of_nonneg hL (hu0 x)
  have ratio_one (x : X) : u x / (L + u x) ≤ 1 := (div_le_one (hsum x)).mpr (by linarith)
  have weighted : Integrable (fun x => u x / (L + u x) * ‖ω x‖ ^ 2) μ :=
    base.bdd_mul (c := 1) (hu.div (measurable_const.add hu)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hu0 x) (hsum x).le)]
      exact ratio_one x)
  calc
    _ ≤ ∫ x, M / L * ‖ω x‖ ^ 2 + tail.indicator (fun y => ‖ω y‖ ^ 2) x ∂μ := by
      apply integral_mono weighted ((base.const_mul _).add (base.indicator ht))
      intro x
      change u x / (L + u x) * ‖ω x‖ ^ 2 ≤ M / L * ‖ω x‖ ^ 2 +
        tail.indicator (fun y => ‖ω y‖ ^ 2) x
      by_cases hx : x ∈ tail
      · rw [Set.indicator_of_mem hx]
        have h := mul_le_mul_of_nonneg_right (ratio_one x) (sq_nonneg ‖ω x‖)
        linarith [mul_nonneg (div_nonneg hM hL.le) (sq_nonneg ‖ω x‖)]
      · rw [Set.indicator_of_notMem hx, add_zero]
        have small : u x ≤ M := le_of_not_gt hx
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact (div_le_div_of_nonneg_left (hu0 x) hL (le_add_of_nonneg_right (hu0 x))).trans
          (div_le_div_of_nonneg_right small hL.le)
    _ = _ := by
      rw [integral_add (base.const_mul _) (base.indicator ht), integral_const_mul,
        normalized, mul_one, integral_indicator ht]
