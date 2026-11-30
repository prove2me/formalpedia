-- Prove2me | Theorems.hex_3c.hex_5c.Thm_Formalism_MainNotions_WachCoordinates_rF_le
-- name    : Formalism.MainNotions.WachCoordinates.rF_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:22:29.081052+00:00
-- url     : https://prove2.me/theorems/3c5c59c9-f769-5ef3-8826-07c515585503
-- title:
--   Wach Coordinates: r F le
-- statement:
--   The Wach Coordinates construction uses the r F le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BoundedNumeratorPowerSummability.lean#L100-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BoundedNumeratorPowerSummability.lean#L100-L147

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

theorem Formalism.MainNotions.WachCoordinates.rF_le (l : ℕ) (hl : 3 ≤ l) (n : ℕ) [NeZero n] (H : ZMod n → ℕ) (G h j : ℕ) (c : ZMod n)
    (h1 : 1 ≤ h) (hH : ∀ x, H x ≤ 2 * h)
    (hG : ∀ k : ℕ, 1 ≤ k → k ≤ j → H (c + (k : ZMod n)) ≤ 2 * G) :
    (rF l n H c : ℝ) ≤
      20 * ((G : ℝ) / l + (h : ℝ) / ((l : ℝ) - 1) ^ (j + 1) + Real.logb l h + 1) := by sorry
