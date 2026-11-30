-- Prove2me | solution 1 for Formalism.CohomologicalDescent.RealLocalDeltaNabla.delta_stable_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T23:33:44.070248+00:00
-- url     : https://prove2.me/submissions/4b639d70-638e-4b7c-b4cb-9bd638e8bf0e

import Definitions.hex_18.hex_af.Def_Formalism_PieriBlockIdeals_LocalFaithfullyFlat
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_0f.hex_51.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ExactExponentLatticeIncl
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Theorems.hex_f8.hex_b1.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_nablaRep_mem_delta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial TensorProduct
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.RealLocalDeltaNabla
open Formalism.GradedWeylDivisibility Formalism.UG Formalism.RankGapBounds.JumpSetsAlt Formalism.RankGapBounds.FormsTensorLocalization Formalism.CohomologicalDescent.LA Formalism.CohomologicalDescent.SL2BinomialLattices
namespace Formalism.CohomologicalDescent.RealLocalDeltaNabla
theorem _root_.solution : DeltaStable := by
  intro O _ ι r n hn ν
  refine ⟨fun g x hx => nablaRep_mem_delta O ι r n hn ν g x hx, fun G _ K φ => ?_⟩
  unfold IsStable levelRep
  intro k x hx
  exact nablaRep_mem_delta O ι r n hn ν (φ k) x hx
end Formalism.CohomologicalDescent.RealLocalDeltaNabla
