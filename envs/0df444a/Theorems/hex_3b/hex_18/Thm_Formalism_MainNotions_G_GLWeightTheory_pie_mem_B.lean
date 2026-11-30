-- Prove2me | Theorems.hex_3b.hex_18.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_mem_B
-- name    : Formalism.MainNotions.G.GLWeightTheory.pie_mem_B
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:53:11.65537+00:00
-- url     : https://prove2.me/theorems/3b18755d-0739-410b-81d1-cfa015d27743
-- title:
--   GLWeight Theory: pie mem B
-- statement:
--   The GLWeight Theory construction uses the pie mem B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PositivityConditionHolds.lean#L173-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PositivityConditionHolds.lean#L173-L176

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

theorem Formalism.MainNotions.G.GLWeightTheory.pie_mem_B {n : ℕ} {lam mu : Fin n → ℕ} {j : Fin n} :
    j ∈ pie_B lam mu ↔ 0 < j.val ∧ lam (pie_pr j) < mu j := by sorry
