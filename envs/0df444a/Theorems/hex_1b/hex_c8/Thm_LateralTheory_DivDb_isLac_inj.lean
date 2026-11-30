-- Prove2me | Theorems.hex_1b.hex_c8.Thm_LateralTheory_DivDb_isLac_inj
-- name    : LateralTheory.DivDb.isLac_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:45:56.591654+00:00
-- url     : https://prove2.me/theorems/1bc8e633-9107-55eb-a2dd-7bee06c83b51
-- title:
--   Div Db: is Lac inj
-- statement:
--   The Div Db construction uses the is Lac inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/OpenCoset.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/OpenCoset.lean#L12-L14

import Mathlib
import Definitions.hex_27.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_DivWCoreLacUseType
import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ} {Γ : Type} [Group Γ]

theorem LateralTheory.DivDb.isLac_inj {e : Fin n → C} (h : IsLac e) : Function.Injective e := by sorry
