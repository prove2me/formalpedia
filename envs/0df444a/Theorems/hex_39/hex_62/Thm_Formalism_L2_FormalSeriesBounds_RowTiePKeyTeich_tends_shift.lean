-- Prove2me | Theorems.hex_39.hex_62.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyTeich_tends_shift
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich.tends_shift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:44:33.49456+00:00
-- url     : https://prove2.me/theorems/396238ee-d816-58c6-8894-c11d32e85c76
-- title:
--   Row Tie PKey Teich: tends shift
-- statement:
--   The Row Tie PKey Teich construction uses the tends shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyTeich2.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyTeich2.lean#L73-L77

import Definitions.hex_81.hex_34.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeichDef
import Definitions.hex_d2.hex_b1.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeich2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich
open RowTiePKey RowTiePE0
variable {C : Type} [Field C] {V : VF C} {n : ℕ}

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich.tends_shift {s : ℕ → C} {x : C} (h : Tends V s x) : Tends V (fun k => s (k + 1)) x := by sorry
