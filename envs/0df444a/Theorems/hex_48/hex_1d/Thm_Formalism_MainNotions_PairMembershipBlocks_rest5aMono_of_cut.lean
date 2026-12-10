-- Prove2me | Theorems.hex_48.hex_1d.Thm_Formalism_MainNotions_PairMembershipBlocks_rest5aMono_of_cut
-- name    : Formalism.MainNotions.PairMembershipBlocks.rest5aMono_of_cut
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T04:51:10.028763+00:00
-- url     : https://prove2.me/theorems/481d57a9-5f21-5418-88bb-1bf7b2ea638d
-- title:
--   Pair Membership Blocks: rest5a Mono of cut
-- statement:
--   The Pair Membership Blocks construction uses the rest5a Mono of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffOneTTens.lean#L281-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffOneTTens.lean#L281-L287

import Definitions.hex_9d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt
import Definitions.hex_d2.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_SymGSupport
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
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

theorem Formalism.MainNotions.PairMembershipBlocks.rest5aMono_of_cut (hT : RestT) (hN : RestN) (hTh : RestTh) (hP : RestPl) (hSP : RestSP)
    (hAr : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C : ℝ, C₁ ≤ C → ∀ CLa : ℝ, RestArithStep C CLa)
    (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : Lemma5aMonomial D CLa Ck Crk Cdeg := by sorry
