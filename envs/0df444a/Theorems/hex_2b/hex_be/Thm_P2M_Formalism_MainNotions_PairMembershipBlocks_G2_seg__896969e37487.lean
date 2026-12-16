-- Prove2me | Theorems.hex_2b.hex_be.Thm_P2M_Formalism_MainNotions_PairMembershipBlocks_G2_seg__896969e37487
-- name    : P2M_Formalism_MainNotions_PairMembershipBlocks_G2_seg__896969e37487
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:56:45.162495+00:00
-- url     : https://prove2.me/theorems/2bbec4e4-cc4d-51ff-b557-8dac3a4a570c
-- title:
--   P2 M Formalism Main Notions Pair Membership Blocks G2 seg  896969e37487: P2 M Formalism Main Notions Pair Membership Blocks G2 seg  896969e37487
-- statement:
--   The P2 M Formalism Main Notions Pair Membership Blocks G2 seg  896969e37487 construction uses the P2 M Formalism Main Notions Pair Membership Blocks G2 seg  896969e37487 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/FrameZeroLe.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/FrameZeroLe.lean#L34-L42

import Definitions.hex_d2.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_SymGSupport
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Definitions.hex_52.hex_d0.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_FrameZeroLe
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
open Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.PairMembershipBlocks.G2
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}

theorem P2M_Formalism_MainNotions_PairMembershipBlocks_G2_seg__896969e37487 (hV : Fr.Valid L₁ N₁) {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}
    (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (x : TL J nL r) :
    Fr.fr (segZ x.1 - 1) (r - 1) < posTL Fr x ∧ posTL Fr x ≤ Fr.fr (segZ x.1) (r - 1) := by sorry

alias «Formalism».«MainNotions».«PairMembershipBlocks».«G2».«seg'» := P2M_Formalism_MainNotions_PairMembershipBlocks_G2_seg__896969e37487
