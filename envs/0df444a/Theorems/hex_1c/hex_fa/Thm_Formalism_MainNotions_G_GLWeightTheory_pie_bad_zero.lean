-- Prove2me | Theorems.hex_1c.hex_fa.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_bad_zero
-- name    : Formalism.MainNotions.G.GLWeightTheory.pie_bad_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:45:03.181452+00:00
-- url     : https://prove2.me/theorems/1cfab704-7e25-5589-b2c6-5a1466282062
-- title:
--   GLWeight Theory: pie bad zero
-- statement:
--   The GLWeight Theory construction uses the pie bad zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PositivityConditionHolds.lean#L207-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PositivityConditionHolds.lean#L207-L282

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
open Classical

theorem Formalism.MainNotions.G.GLWeightTheory.pie_bad_zero (n b : ℕ) (lam : Fin n → ℕ) (hlam : Antitone lam) :
    ∑ mu ∈ (pie_S lam b).filter (fun mu => (pie_B lam mu).Nonempty), alt n (mu + rhoN n) = 0 := by sorry
