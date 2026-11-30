-- Prove2me | Theorems.hex_2c.hex_db.Thm_GlobalTheory_PlaceProj_mm_sub
-- name    : GlobalTheory.PlaceProj.mm_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:03:29.689875+00:00
-- url     : https://prove2.me/theorems/2cdb1a10-8f1f-5928-b1f3-7c4152f668ac
-- title:
--   Place Proj: mm sub
-- statement:
--   The Place Proj construction uses the mm sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L22-L23

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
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
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C}

theorem GlobalTheory.PlaceProj.mm_sub {a b : C} (ha : V.MM a) (hb : V.MM b) : V.MM (a - b) := by sorry
