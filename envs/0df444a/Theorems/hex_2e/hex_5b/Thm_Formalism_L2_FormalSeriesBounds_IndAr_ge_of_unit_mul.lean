-- Prove2me | Theorems.hex_2e.hex_5b.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ge_of_unit_mul
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.ge_of_unit_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:13:55.643178+00:00
-- url     : https://prove2.me/theorems/2e5bde06-55cc-5e9c-8cc9-47d9fc32641d
-- title:
--   Ind Ar: ge of unit mul
-- statement:
--   The Ind Ar construction uses the ge of unit mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L158-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L158-L160

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.IndAr.ge_of_unit_mul {δ : ℝ} {u y : C} (hu : V.v u = 0) (h : V.Ge δ (u * y)) : V.Ge δ y := by sorry
