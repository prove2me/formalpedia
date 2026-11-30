-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.AStep.pderiv_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:48:22.186289+00:00
-- url     : https://prove2.me/submissions/b51018a2-bcd9-4ecb-8ec2-8607d424b5b7

import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_85.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_IsExtAtOfDiff
import Theorems.hex_0d.hex_5d.Thm_PositivityTheory_SiegelWeilFormula_AStep_iterDerivPow
import Theorems.hex_5a.hex_ac.Thm_PositivityTheory_SiegelWeilFormula_AStep_polyFac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology GlobalTheory.Cont
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.AStep
namespace PositivityTheory.SiegelWeilFormula.AStep
theorem _root_.solution (p : Polynomial ℂ) (s₀ : ℂ) (j : ℕ) (hj : j < p.rootMultiplicity s₀) :
    iteratedDeriv j (fun z => p.eval z) s₀ = 0 := by
  obtain ⟨q, hq, -⟩ := polyFac p s₀
  exact (iterDerivPow _ _ (fun z => q.eval z) s₀ (q.differentiable.analyticAt s₀)
    (Eventually.of_forall hq)).1 j hj
end PositivityTheory.SiegelWeilFormula.AStep
