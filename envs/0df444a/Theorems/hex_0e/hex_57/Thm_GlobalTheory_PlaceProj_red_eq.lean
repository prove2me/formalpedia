-- Prove2me | Theorems.hex_0e.hex_57.Thm_GlobalTheory_PlaceProj_red_eq
-- name    : GlobalTheory.PlaceProj.red_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:16.605462+00:00
-- url     : https://prove2.me/theorems/0e577688-c933-5244-acc1-38680d33a82e
-- title:
--   Place Proj: red eq
-- statement:
--   The Place Proj construction uses the red eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L307-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L307-L308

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
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]

theorem GlobalTheory.PlaceProj.red_eq {ψ φ : O →+* C} (hψ : ∀ x, V.Ge 0 (ψ x)) (hφ : ∀ x, V.Ge 0 (φ x)) (x y : O) :
    red ψ hψ x = red φ hφ y ↔ V.MM (ψ x - φ y) := by sorry
