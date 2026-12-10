-- Prove2me | Theorems.hex_1e.hex_45.Thm_Formalism_MainNotions_PairMembershipBlocks_mem_LLset
-- name    : Formalism.MainNotions.PairMembershipBlocks.mem_LLset
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T20:43:22.560352+00:00
-- url     : https://prove2.me/theorems/1e45c243-af93-508d-a807-49e63fcca1a7
-- title:
--   Pair Membership Blocks: mem LLset
-- statement:
--   The Pair Membership Blocks construction uses the mem LLset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/WBound.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/WBound.lean#L37-L40

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_8e.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WBound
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
open Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)

theorem Formalism.MainNotions.PairMembershipBlocks.mem_LLset (j x : ℤ) : x ∈ Fr.LLset j ↔
    (Fr.fr (j - 1) (r - 1) < x ∧ x < Fr.fr j 0) ∧ posOf n' x ∈ Fr.TT := by sorry
