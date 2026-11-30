-- Prove2me | Theorems.hex_2c.hex_aa.Thm_Formalism_MainNotions_ColumnSystems_Pf_choose_ratio
-- name    : Formalism.MainNotions.ColumnSystems.Pf.choose_ratio
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:03:43.954056+00:00
-- url     : https://prove2.me/theorems/2caa842c-774f-599d-bb0e-ddb12e949bf2
-- title:
--   Pf: choose ratio
-- statement:
--   The Pf construction uses the choose ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L11-L36

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.choose_ratio (A x n : ℕ) (Q θ : ℝ) (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (h : ∀ t : ℕ, 1 ≤ t → θ * ((x : ℝ) + t) ≤ Q * ((A : ℝ) + t)) :
    θ ^ n * (sd n x : ℝ) ≤ Q ^ n * (sd n A : ℝ) := by sorry
