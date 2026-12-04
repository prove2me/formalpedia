-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.theorem_A_closed_of_nine_open_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:08:03.19333+00:00
-- url     : https://prove2.me/submissions/333dddea-66f1-487b-b096-79f0a3ab4134

import Definitions.hex_a6.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromEightToSeven
import Definitions.hex_f4.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDirOfLvl
import Definitions.hex_06.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromNineToEight
import Theorems.hex_75.hex_0e.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restricted_bounds_weaken_from_nine_to_eight
import Theorems.hex_bc.hex_f8.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_theorem_A_closed_of_eight_open_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : RestOpen9E D) : IntegralityFromMetricForLargeConstants D :=
  theorem_A_closed_of_eight_open_bounds D (restricted_bounds_weaken_from_nine_to_eight D h)
end Formalism.MainNotions.G.SymmetricFormBlocks
