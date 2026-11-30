-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:30:26.990048+00:00
-- url     : https://prove2.me/submissions/b73d41c5-92ca-4c5c-b0b0-9affe89fbf05

import Definitions.hex_59.hex_37.Def_ReciprocityTheory_L2DbarEstimates_JacobianInterpolationStatement
import Definitions.hex_bb.hex_7a.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_Imports
import Definitions.hex_1b.hex_c1.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_MvBlowup
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates
open MeasureTheory Metric Filter Topology
open scoped ENNReal
namespace ReciprocityTheory.L2DbarEstimates
theorem _root_.solution (n : ℕ) : EXTStatement n := by
  intro c r F u hF hu hL
  have hset : Metric.ball c r \ {y | F y = 0} = Metric.ball c r ∩ F ⁻¹' {(0 : ℂ)}ᶜ := by
    apply Set.ext
    intro y
    simp [Set.mem_diff]
  have hZ : IsOpen (Metric.ball c r \ {y | F y = 0}) := by
    rw [hset]
    exact hF.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
  have hint : IntegrableOn (fun z => ‖u z‖ ^ 2) (Metric.ball c r \ {z | F z = 0}) := by
    refine ⟨((hu.continuousOn.norm).pow 2).aestronglyMeasurable hZ.measurableSet, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => by positivity)).2 hL
  exact C.ext n (Metric.ball c r) F u Metric.isOpen_ball hF hu hint
end ReciprocityTheory.L2DbarEstimates
