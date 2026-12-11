-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.restOneOp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T20:59:57.11052+00:00
-- url     : https://prove2.me/submissions/f6c9c15c-0eed-4472-ad17-6907731c621f

import Definitions.hex_e3.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffMonomial
import Definitions.hex_d7.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestOneOpOf
import Theorems.hex_d2.hex_38.Thm_Formalism_MainNotions_PairMembershipBlocks_oneOpStep_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (h : OpSteps) (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : RestOneOp D CLa Ck Crk Cdeg :=
  fun _ => ⟨1, one_pos, fun C _ => oneOpStep_of D h C CLa⟩
end Formalism.MainNotions.PairMembershipBlocks
