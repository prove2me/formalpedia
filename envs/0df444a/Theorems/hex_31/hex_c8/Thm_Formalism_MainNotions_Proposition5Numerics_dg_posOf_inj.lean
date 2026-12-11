-- Prove2me | Theorems.hex_31.hex_c8.Thm_Formalism_MainNotions_Proposition5Numerics_dg_posOf_inj
-- name    : Formalism.MainNotions.Proposition5Numerics.dg_posOf_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T13:46:34.629488+00:00
-- url     : https://prove2.me/theorems/31c818b7-6c34-5da3-8d8c-7e43807c939c
-- title:
--   Proposition5 Numerics: dg pos Of inj
-- statement:
--   The Proposition5 Numerics construction uses the dg pos Of inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValuationOneEqZero.lean#L23-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValuationOneEqZero.lean#L23-L46

import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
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
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.dg_posOf_inj {y a b : ℤ} (ha : y ≤ a ∧ a < y + n') (hb : y ≤ b ∧ b < y + n') (h : posOf n' a = posOf n' b) :
    a = b := by sorry
