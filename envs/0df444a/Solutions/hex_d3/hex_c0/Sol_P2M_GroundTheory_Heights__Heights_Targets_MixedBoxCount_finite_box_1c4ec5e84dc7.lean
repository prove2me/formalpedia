-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_MixedBoxCount_finite_box_1c4ec5e84dc7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:03:23.851638+00:00
-- url     : https://prove2.me/submissions/3fc97133-35d8-4a2a-9824-39e230a78a67

import Mathlib
import Definitions.hex_c2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsMixedBoxCount
import Definitions.hex_20.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLatticeCountVolume
import Definitions.hex_98.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PMixedBoxCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Metric
open scoped ENNReal NNReal
open GroundTheory.Heights₂.Heights.Targets.MixedBoxCount
open scoped Classical
namespace GroundTheory.Heights₂.Heights.Targets.MixedBoxCount
theorem _root_.solution (F : Type) [Field F] [NumberField F] (La : Submodule ℤ (mixedSpace F))
    [DiscreteTopology La] (f : InfinitePlace F → ℝ) (hf : ∀ w, 0 < f w) :
    {y : mixedSpace F | y ∈ La ∧ ∀ w, normAtPlace w y ≤ f w}.Finite := by
  have hsub : {y : mixedSpace F | y ∈ La ∧ ∀ w, normAtPlace w y ≤ f w} ⊆
      closedBall 0 (∑ w, f w) ∩ (La : Set (mixedSpace F)) := by
    rintro y ⟨hyL, hy⟩
    refine ⟨?_, hyL⟩
    rw [mem_closedBall_zero_iff, norm_eq_sup'_normAtPlace]
    refine Finset.sup'_le _ _ fun w _ => (hy w).trans ?_
    exact Finset.single_le_sum (fun v _ => (hf v).le) (Finset.mem_univ w)
  refine Set.Finite.subset ?_ hsub
  refine Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall ?_
  rw [← Submodule.coe_toAddSubgroup]
  exact AddSubgroup.isClosed_of_discrete
end GroundTheory.Heights₂.Heights.Targets.MixedBoxCount
