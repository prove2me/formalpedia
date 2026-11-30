-- Prove2me | Theorems.hex_46.hex_f3.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_sw_self
-- name    : Formalism.MainNotions.G.GLWeightTheory.pie_sw_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:52:09.968849+00:00
-- url     : https://prove2.me/theorems/46f39fd2-a632-44f3-b011-0c6abd57f96b
-- title:
--   GLWeight Theory: pie sw self
-- statement:
--   The GLWeight Theory construction uses the pie sw self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PositivityConditionHolds.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PositivityConditionHolds.lean#L24-L29

import Definitions.hex_ad.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
import Definitions.hex_a3.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PositivityConditionHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.pie_sw_self {n : ℕ} (mu : Fin n → ℕ) (j : Fin n) : pie_sw mu j j = mu (pie_pr j) + 1 := by sorry
