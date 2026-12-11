-- Prove2me | Theorems.hex_2c.hex_15.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_posU_lt_iff__0098f383213b
-- name    : P2M_Formalism_MainNotions_Proposition5Numerics_posU_lt_iff__0098f383213b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T16:51:16.848738+00:00
-- url     : https://prove2.me/theorems/2c15e176-94d2-5283-8ebb-852b2dc9e0bc
-- title:
--   P2 M Formalism Main Notions Proposition5 Numerics pos U lt iff  0098f383213b: P2 M Formalism Main Notions Proposition5 Numerics pos U lt iff  0098f383213b
-- statement:
--   The P2 M Formalism Main Notions Proposition5 Numerics pos U lt iff  0098f383213b construction uses the P2 M Formalism Main Notions Proposition5 Numerics pos U lt iff  0098f383213b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PosULeIff.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PosULeIff.lean#L16-L18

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

theorem P2M_Formalism_MainNotions_Proposition5Numerics_posU_lt_iff__0098f383213b (hV : Fr.Valid L₁ N₁) (j : ℤ) (N : ℕ) (hN : N = (Fr.LLset j).card) (a b : ℕ) (ha : a < N + r)
    (hb : b < N + r) : posU Fr N j a < posU Fr N j b ↔ a < b := by sorry

alias «Formalism».«MainNotions».«Proposition5Numerics».«posU_lt_iff'» := P2M_Formalism_MainNotions_Proposition5Numerics_posU_lt_iff__0098f383213b
