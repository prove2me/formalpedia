-- Prove2me | solution 1 for IndepSets.setIntegral_eq_mul_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:13:44.319324+00:00
-- url     : https://prove2.me/submissions/2ac72ba4-b338-4597-bb69-3739790d51c5

import Theorems.hex_fb.hex_32.Thm_ENNReal_div_le_one_of_le
import Theorems.hex_a6.hex_aa.Thm_ENNReal_div_pow
import Theorems.hex_3a.hex_70.Thm_ENNReal_le_one_div_iff
import Theorems.hex_8c.hex_cb.Thm_ENNReal_ofReal_one_div
import Theorems.hex_bc.hex_35.Thm_ENNReal_one_le_toReal
import Theorems.hex_6e.hex_37.Thm_ENNReal_rpow_iSup
import Theorems.hex_c2.hex_bb.Thm_ENNReal_sum_geometric_two_le
import Theorems.hex_a1.hex_9f.Thm_ENNReal_toReal_pos_of_one_le
import Theorems.hex_e1.hex_bc.Thm_Metric_IsSeparated_pairwiseDisjoint_closedEBall
import Theorems.hex_c2.hex_4d.Thm_Metric_IsSeparated_pairwiseDisjoint_eball
import Theorems.hex_dc.hex_a4.Thm_Metric_nonempty_closedEBall
import Theorems.hex_4c.hex_c9.Thm_Module_finrank_ne_zero
import Theorems.hex_ea.hex_c8.Thm_Monotone_const_smul_of_nonneg
import Theorems.hex_65.hex_d9.Thm_Monotone_finset_sum
import Theorems.hex_bb.hex_aa.Thm_ProbabilityTheory_singleton_indepSets_comap_iff
import Theorems.hex_52.hex_07.Thm_closedEBall_add_closedEBall
import Theorems.hex_dd.hex_75.Thm_div_left_injective_u2080__p2m_b04a3545c62b
import Definitions.hex_20.hex_9c.Def_BrownianMotion_Auxiliary_ENNReal_F000_BM8fd8dc52
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne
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



namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y Z : Ω → ℝ} (c : ℝ)

end ProbabilityTheory

open ProbabilityTheory MeasurableSpace

theorem solution {Ω 𝓧 : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {m𝓧 : MeasurableSpace 𝓧} {X : Ω → 𝓧} [IsZeroOrProbabilityMeasure μ]
    {f : 𝓧 → ℝ} {A : Set Ω} (hA1 : IndepSets {A} {s | MeasurableSet[m𝓧.comap X] s} μ)
    (hX : Measurable X) (hA2 : MeasurableSet A)
    (hf : AEStronglyMeasurable f (μ.map X)) :
    ∫ ω in A, f (X ω) ∂μ = μ.real A * ∫ ω, f (X ω) ∂μ :=
  calc ∫ ω in A, f (X ω) ∂μ
    = ∫ ω, (A.indicator 1 ω) * f (X ω) ∂μ := by
        rw [← integral_indicator hA2]
        congr with ω
        by_cases hω : ω ∈ A <;> simp [hω]
  _ = ∫ ω, id (A.indicator 1 ω) * f (X ω) ∂μ := by simp
  _ = μ.real A * ∫ ω, f (X ω) ∂μ := by
    rw [IndepFun.integral_fun_comp_mul_comp]
    · simp [integral_indicator_one hA2]
    · exact (singleton_indepSets_comap_iff hX hA2).1 hA1
    · exact (aemeasurable_indicator_const_iff 1).2 hA2.nullMeasurableSet
    · exact hX.aemeasurable
    · fun_prop
    · exact hf
