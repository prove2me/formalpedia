-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.T5.tens_add_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:14:15.510183+00:00
-- url     : https://prove2.me/submissions/8410d9af-f9f1-4ed2-9e98-c360d0a38d14

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight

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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.T5
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.PairMembershipBlocks
variable {σ τ Kf : Type} [Field Kf]
namespace Formalism.MainNotions.PairMembershipBlocks.T5
theorem _root_.solution (A : MvPolynomial σ Kf) (G G' : MvPolynomial τ Kf) :
    tens A (G + G') = tens A G + tens A G' := by
  unfold tens
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun mo _ => ?_
  rw [smul_add, map_add]
end Formalism.MainNotions.PairMembershipBlocks.T5
