-- Prove2me | solution 1 for InnerProductSpace.volume_closedBall_div_u0027__p2m_00b40815a546_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:32:54.458155+00:00
-- url     : https://prove2.me/submissions/d5285c88-ca27-4924-a475-a932367212b0

import Definitions.hex_20.hex_9c.Def_BrownianMotion_Auxiliary_ENNReal_F000_BM8fd8dc52
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.MetricSeparated


/-!
# Measure theory lemmas to be upstreamed to Mathlib
-/


open MeasureTheory WithLp

open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

section CondExp

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {f g : Ω → E}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

end CondExp

attribute [fun_prop] aemeasurable_id'

namespace ProbabilityTheory

section covariance

end covariance

end ProbabilityTheory

--generalizing `MeasureTheory.Measure.addHaar_ball_center`

open Metric

theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x y : E) (r s : ℝ≥0∞) :
    volume (Metric.closedEBall x r) / volume (Metric.closedEBall y s) =
      (r / s) ^ (Module.finrank ℝ E)  := by
  rcases subsingleton_or_nontrivial E with h | h
  · have huniv : ∀ (z : E) (t : ℝ≥0∞), Metric.closedEBall z t = Set.univ := fun z t => by
      refine Set.eq_univ_of_forall fun w => ?_
      rw [Subsingleton.elim w z]
      exact Metric.mem_closedEBall_self
    rw [huniv, huniv, Module.finrank_zero_of_subsingleton, pow_zero]
    have h1 : volume (Set.univ : Set E) = 1 := by
      have b := stdOrthonormalBasis ℝ E
      have hb := b.volume_parallelepiped
      have : (parallelepiped b : Set E) = Set.univ := by
        refine Set.eq_univ_of_forall fun w => ?_
        have h0 : (0:E) ∈ parallelepiped b := by
          rw [mem_parallelepiped_iff]
          exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
        rw [Subsingleton.elim w 0]; exact h0
      rwa [this] at hb
    rw [h1, div_one]
  · have hn : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
    have hc0 : volume (Metric.ball (0:E) 1) ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
    have hct : volume (Metric.ball (0:E) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have key : ∀ (z : E) (t : ℝ≥0∞), volume (Metric.closedEBall z t) = volume (Metric.ball (0:E) 1) * t ^ Module.finrank ℝ E := by
      intro z t
      by_cases ht : t = ⊤
      · subst ht
        have : Metric.closedEBall z ⊤ = Set.univ := Set.eq_univ_of_forall fun w => by
          rw [Metric.mem_closedEBall]; exact le_top
        rw [this, ENNReal.top_pow hn, ENNReal.mul_top hc0]
        have : (volume : MeasureTheory.Measure E) Set.univ = ⊤ := MeasureTheory.measure_univ_of_isAddLeftInvariant volume
        exact this
      · lift t to NNReal using ht with ρ
        rw [Metric.closedEBall_coe, MeasureTheory.Measure.addHaar_closedBall volume z ρ.coe_nonneg, mul_comm,
          ENNReal.ofReal_pow ρ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    rw [key, key, ENNReal.mul_div_mul_left _ _ hc0 hct]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]


