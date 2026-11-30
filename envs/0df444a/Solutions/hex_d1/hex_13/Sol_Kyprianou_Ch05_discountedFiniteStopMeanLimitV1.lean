-- Prove2me | solution 1 for Kyprianou.Ch05.discountedFiniteStopMeanLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:28:50.913672+00:00
-- url     : https://prove2.me/submissions/0560e36b-85f5-460b-826a-0efee49c73de

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Removing the vanishing exponential discount does not change the
limiting expectation of a sequence of bounded hitting means. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (s : ℕ → Ω → ℝ≥0) (g : ℕ → Ω → ℝ≥0∞)
    (hs : ∀ n, AEMeasurable (s n) P) (hg : ∀ n, AEMeasurable (g n) P)
    (hc : ∀ᵐ w ∂P, Tendsto (fun n => s n w) atTop (𝓝 0))
    (hb : ∀ n w, g n w ≤ 1) (L : ℝ≥0∞)
    (hL : Tendsto (fun n => ∫⁻ w, ENNReal.ofReal (Real.exp (-(s n w : ℝ))) *
      g n w ∂P) atTop (𝓝 L)) :
    Tendsto (fun n => ∫⁻ w, g n w ∂P) atTop (𝓝 L) := by
  let D : ℕ → Ω → ℝ≥0∞ := fun n w => ENNReal.ofReal (Real.exp (-(s n w : ℝ)))
  have hD (n : ℕ) : AEMeasurable (D n) P :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_neg.comp measurable_coe_nnreal_real))).comp_aemeasurable (hs n)
  have hDb (n : ℕ) (w : Ω) : D n w ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (s n w).2))
  have hconv : Tendsto (fun n => ∫⁻ w, 1 - D n w ∂P) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := P)
      (F := fun n w => 1 - D n w) (f := fun _ => 0)
      (fun _ => 1) (fun n => aemeasurable_const.sub (hD n))
      (fun n => Eventually.of_forall fun w => tsub_le_self) (by simp)
      (by
        filter_upwards [hc] with w hw
        have hd := ((ENNReal.continuous_ofReal.comp
          (Real.continuous_exp.comp continuous_subtype_val.neg)).continuousAt.tendsto.comp hw)
        change Tendsto (fun n => D n w) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (-((0 : ℝ≥0) : ℝ))))) at hd
        have hd' : Tendsto (fun n => D n w) atTop (𝓝 1) := by
          simpa only [NNReal.coe_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one] using hd
        simpa [Function.comp_def] using (ENNReal.continuous_sub_left (by simp : (1 : ℝ≥0∞) ≠ ⊤)).continuousAt.tendsto.comp hd')
    simpa using h
  have hlow (n : ℕ) : (∫⁻ w, D n w * g n w ∂P) ≤ ∫⁻ w, g n w ∂P := by
    apply lintegral_mono
    intro w
    exact mul_le_of_le_one_left' (hDb n w)
  have hupp (n : ℕ) : (∫⁻ w, g n w ∂P) ≤
      (∫⁻ w, D n w * g n w ∂P) + ∫⁻ w, 1 - D n w ∂P := by
    have he := lintegral_add_left' (f := fun w => D n w * g n w) ((hD n).mul (hg n)) (fun w => 1 - D n w)
    rw [← he]
    apply lintegral_mono
    intro w
    calc
      g n w = (D n w + (1 - D n w)) * g n w := by
        rw [add_tsub_cancel_of_le (hDb n w), one_mul]
      _ ≤ D n w * g n w + (1 - D n w) := by
        rw [add_mul]
        exact add_le_add (le_refl _) (mul_le_of_le_one_right' (hb n w))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hL
    (by simpa [D] using hL.add hconv) hlow hupp
