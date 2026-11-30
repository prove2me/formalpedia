-- Prove2me | Theorems.hex_00.hex_44.Thm_Formalism_MainNotions_WachCoordinates_kappa_exponent_le_valuation
-- name    : Formalism.MainNotions.WachCoordinates.kappa_exponent_le_valuation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:02:51.200943+00:00
-- url     : https://prove2.me/theorems/0044cf3a-21f5-4d8c-8fe5-630d399587c0
-- title:
--   Wach Coordinates: kappa exponent le valuation
-- statement:
--   The Wach Coordinates construction uses the kappa exponent le valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L113-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L113-L122

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)

theorem Formalism.MainNotions.WachCoordinates.kappa_exponent_le_valuation (l E L : ℕ) {JS JS' : Finset ℤ} (hsub : JS ⊆ JS') (hE : E ≤ L) :
    Formalism.ExponentWindows.E.kapExp l E JS ≤ vPP1 l L JS' := by sorry
