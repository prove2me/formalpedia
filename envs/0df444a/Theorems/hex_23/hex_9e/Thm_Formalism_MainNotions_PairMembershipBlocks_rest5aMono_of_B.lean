-- Prove2me | Theorems.hex_23.hex_9e.Thm_Formalism_MainNotions_PairMembershipBlocks_rest5aMono_of_B
-- name    : Formalism.MainNotions.PairMembershipBlocks.rest5aMono_of_B
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T20:43:23.835403+00:00
-- url     : https://prove2.me/theorems/239e64d2-3eb4-5790-b59c-cbcdb246a008
-- title:
--   Pair Membership Blocks: rest5a Mono of B
-- statement:
--   The Pair Membership Blocks construction uses the rest5a Mono of B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlanePairsOnBlocksAt.lean#L163-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlanePairsOnBlocksAt.lean#L163-L167

import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
import Definitions.hex_9d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords

theorem Formalism.MainNotions.PairMembershipBlocks.rest5aMono_of_B (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (h : PlanePairsOnBlocks D CLa Ck Crk Cdeg) :
    Lemma5aMonomial D CLa Ck Crk Cdeg := by sorry
