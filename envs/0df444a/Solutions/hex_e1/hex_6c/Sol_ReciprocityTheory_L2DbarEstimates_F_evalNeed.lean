-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.F.evalNeed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:05.337564+00:00
-- url     : https://prove2.me/submissions/736b27f8-72d3-49ce-8c5d-26214db31ba9

import Definitions.hex_e5.hex_15.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedCoreOfRegM
import Definitions.hex_d9.hex_43.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedEval
import Definitions.hex_9b.hex_c7.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_Closed
import Theorems.hex_2a.hex_08.Thm_ReciprocityTheory_L2DbarEstimates_F_continuous_of_smoothR
import Theorems.hex_83.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_F_evalPt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.F
theorem _root_.solution (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (hMV : C.MVStatement) :
    I.EvalNeed n M := by
  intro X ps x0 hps
  have hz : IsLocalHomeomorph X.z := X.isLocalHomeomorph
  have hc : Continuous ps := continuous_of_smoothR n X.z hz ps hps
  obtain ⟨C, -, hC⟩ := evalPt n M hMV X.z hz ps hc x0
  exact ⟨C, hC⟩
end ReciprocityTheory.L2DbarEstimates.F
