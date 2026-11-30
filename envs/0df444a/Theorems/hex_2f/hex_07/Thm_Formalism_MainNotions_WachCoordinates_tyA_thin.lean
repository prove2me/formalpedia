-- Prove2me | Theorems.hex_2f.hex_07.Thm_Formalism_MainNotions_WachCoordinates_tyA_thin
-- name    : Formalism.MainNotions.WachCoordinates.tyA_thin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:55:23.516033+00:00
-- url     : https://prove2.me/theorems/2f077eeb-065c-5f32-9290-17e8c9b15d56
-- title:
--   Wach Coordinates: ty A thin
-- statement:
--   The Wach Coordinates construction uses the ty A thin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BoundedNumeratorPowerSummability.lean#L298-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BoundedNumeratorPowerSummability.lean#L298-L300

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability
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

theorem Formalism.MainNotions.WachCoordinates.tyA_thin {n : ℕ} {b η : ℕ} {typ : ZMod n → Bool} {sz : ZMod n → ℕ} {i : ZMod n}
    (ht : ¬ (b ≤ sz i ∧ sz i ≤ b + η)) : tyA b η typ sz i = LT.thin := by sorry
