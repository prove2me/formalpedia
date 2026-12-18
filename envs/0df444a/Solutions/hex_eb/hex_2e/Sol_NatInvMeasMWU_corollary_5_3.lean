-- Prove2me | solution 1 for NatInvMeasMWU.corollary_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:36:54.270475+00:00
-- url     : https://prove2.me/submissions/cfeaf92e-fb8b-488b-b607-3453394f36b6

import Theorems.hex_82.hex_b4.Thm_NatInvMeasMWU_theorem_4_1
import Theorems.hex_12.hex_8c.Thm_NatInvMeasMWU_mwu_time_average_tendsto
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace MWUFacts
open NatInvMeasMWU

theorem fMWI_continuous (a b : ℝ) : Continuous (fMWI a b) := by
  have hc : ContinuousOn (fMW a b) unitInterval := by
    intro x hx
    obtain ⟨h0, h1⟩ := hx
    have hE : 0 < Real.exp (a * (x - b)) := Real.exp_pos _
    have hD : x + (1 - x) * Real.exp (a * (x - b)) ≠ 0 := by
      rcases eq_or_lt_of_le h0 with h | h
      · subst h; simpa using (Real.exp_pos (a * (0 - b))).ne'
      · have : 0 ≤ (1 - x) * Real.exp (a * (x - b)) := mul_nonneg (by linarith) hE.le
        linarith
    unfold fMW
    exact (continuousAt_id.div (continuousAt_id.add ((continuousAt_const.sub continuousAt_id).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (continuousAt_id.sub continuousAt_const))))) hD).continuousWithinAt
  exact hc.mapsToRestrict (fMW_mapsTo a b)

theorem coe_iterate (a b : ℝ) (x : unitInterval) (k : ℕ) :
    (((fMWI a b)^[k] x : unitInterval) : ℝ) = mwuTraj a b x k := by
  induction k with
  | zero => simp [mwuTraj]
  | succ k ih =>
    rw [Function.iterate_succ_apply', mwuTraj, Function.iterate_succ_apply', ← mwuTraj, ← ih]
    rfl

theorem fMW_fixed (a b : ℝ) : fMW a b b = b := by
  simp [fMW]

end MWUFacts

open NatInvMeasMWU MWUFacts

theorem solution (N a b : ℝ) (hN : 0 < N) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (x : unitInterval) (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1) :
    ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧ μ (omegaLim (fMWI a b) x) = 1 ∧
      MeasurePreserving (fMWI a b) μ μ ∧
      ∫ t, cost1 N b t ∂μ = cost1 N b b ∧ ∫ t, cost2 N b t ∂μ = cost2 N b b := by
  have hy : Tendsto (fun i : ℕ => timeAvg (fMWI a b) (fun t : unitInterval => (t : ℝ)) (id i) x)
      atTop (𝓝 b) := by
    have := mwu_time_average_tendsto a b ha hb0 hb1 x hx0 hx1
    refine this.congr (fun m => ?_)
    simp [timeAvg, coe_iterate]
  obtain ⟨μ, hμp, hμω, hμint, hμinv⟩ := theorem_4_1 (fMWI a b) (fMWI_continuous a b)
    (fun t : unitInterval => (t : ℝ)) continuous_subtype_val x id tendsto_id b hy
  have hint : Integrable (fun t : unitInterval => (t : ℝ)) μ := by
    refine Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg t.2.1]; exact t.2.2
  refine ⟨μ, hμp, hμω, hμinv, ?_, ?_⟩
  · simp only [cost1]
    rw [integral_const_mul, hμint]
  · simp only [cost2]
    rw [integral_const_mul, integral_sub (integrable_const 1) hint, hμint]
    simp
