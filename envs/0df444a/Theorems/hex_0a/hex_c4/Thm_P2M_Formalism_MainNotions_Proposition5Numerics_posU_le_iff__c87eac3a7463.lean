-- Prove2me | Theorems.hex_0a.hex_c4.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_posU_le_iff__c87eac3a7463
-- name    : P2M_Formalism_MainNotions_Proposition5Numerics_posU_le_iff__c87eac3a7463
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:01:41.386388+00:00
-- url     : https://prove2.me/theorems/0ac4bb76-df3f-5e2b-b213-b3e916f19870
-- title:
--   P2 M Formalism Main Notions Proposition5 Numerics pos U le iff  c87eac3a7463: P2 M Formalism Main Notions Proposition5 Numerics pos U le iff  c87eac3a7463
-- statement:
--   The P2 M Formalism Main Notions Proposition5 Numerics pos U le iff  c87eac3a7463 construction uses the P2 M Formalism Main Notions Proposition5 Numerics pos U le iff  c87eac3a7463 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PosULeIff.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PosULeIff.lean#L20-L22

import Definitions.hex_23.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_FrMemLetters
import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}

theorem P2M_Formalism_MainNotions_Proposition5Numerics_posU_le_iff__c87eac3a7463 (hV : Fr.Valid L₁ N₁) (j : ℤ) (N : ℕ) (hN : N = (Fr.LLset j).card) (a b : ℕ) (ha : a < N + r)
    (hb : b < N + r) : posU Fr N j a ≤ posU Fr N j b ↔ a ≤ b := by sorry

alias «Formalism».«MainNotions».«Proposition5Numerics».«posU_le_iff'» := P2M_Formalism_MainNotions_Proposition5Numerics_posU_le_iff__c87eac3a7463
