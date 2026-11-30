-- Prove2me | Theorems.hex_37.hex_12.Thm_GlobalTheory_PlaceProj_mm_neg
-- name    : GlobalTheory.PlaceProj.mm_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:09:54.643377+00:00
-- url     : https://prove2.me/theorems/3712f93b-41f9-4291-b589-806f3e9294e3
-- title:
--   Place Proj: mm neg
-- statement:
--   The Place Proj construction uses the mm neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L19-L20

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

theorem GlobalTheory.PlaceProj.mm_neg {a : C} (ha : V.MM a) : V.MM (-a) := by sorry
