-- Prove2me | Theorems.hex_12.hex_20.Thm_Formalism_MainNotions_PairMembershipBlocks_le_pred_iff
-- name    : Formalism.MainNotions.PairMembershipBlocks.le_pred_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:32:34.853033+00:00
-- url     : https://prove2.me/theorems/1220d3b2-109c-58f0-8c0c-6f8446f0528b
-- title:
--   Pair Membership Blocks: le pred iff
-- statement:
--   The Pair Membership Blocks construction uses the le pred iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ValSCongrSupp.lean#L69-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ValSCongrSupp.lean#L69-L130

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
import Definitions.hex_cd.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValSCongrSupp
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.PairMembershipBlocks.le_pred_iff (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (j : ℤ) (u : ℕ) (h1 : 1 ≤ u) (hu : u < (Fr.LLset j).card + r)
    (y : ℤ) (hy : y ∈ Fr.letters j) :
    y ≤ posU Fr (Fr.LLset j).card j (u - 1) ↔ y < posU Fr (Fr.LLset j).card j u := by sorry
