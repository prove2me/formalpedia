-- Prove2me | Theorems.hex_0a.hex_5a.Thm_Formalism_MainNotions_PairMembershipBlocks_opCost_eq
-- name    : Formalism.MainNotions.PairMembershipBlocks.opCost_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T20:45:28.755346+00:00
-- url     : https://prove2.me/theorems/0a5af702-454e-5a1e-8ccb-2607acb9f74c
-- title:
--   Pair Membership Blocks: op Cost eq
-- statement:
--   The Pair Membership Blocks construction uses the op Cost eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/UpdDModelLet.lean#L165-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/UpdDModelLet.lean#L165-L167

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_29.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_UpdDModelLet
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
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)

theorem Formalism.MainNotions.PairMembershipBlocks.opCost_eq (s : Fin n') (jz : ℤ) (u : ℕ) : opCost Fr s jz u = cost1 Fr s jz u + cost1 Fr s jz u := by sorry
