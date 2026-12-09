-- Prove2me | Theorems.hex_09.hex_28.Thm_Formalism_MainNotions_Proposition5Numerics_segZ_lt
-- name    : Formalism.MainNotions.Proposition5Numerics.segZ_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T17:42:03.596061+00:00
-- url     : https://prove2.me/theorems/09282ce0-3308-5451-9e54-c55d7a555e63
-- title:
--   Proposition5 Numerics: seg Z lt
-- statement:
--   The Proposition5 Numerics construction uses the seg Z lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundReal.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundReal.lean#L74-L76

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_b6.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundReal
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
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)
variable {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.segZ_lt (j : ZMod J) : segZ j < J := by sorry
