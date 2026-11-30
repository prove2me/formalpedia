-- Prove2me | Theorems.hex_1f.hex_85.Thm_GlobalTheory_PlaceProj_IsLim_ev
-- name    : GlobalTheory.PlaceProj.IsLim.ev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:02:33.211446+00:00
-- url     : https://prove2.me/theorems/1f850d3b-b810-5c7e-9304-957a5f663bb9
-- title:
--   Is Lim: ev
-- statement:
--   The Is Lim construction uses the ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L434-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L434-L436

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
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n : Type} [Fintype n] [DecidableEq n]
variable {ρ : O →+* Matrix n n C} {a : ℕ → O} {M : Matrix n n C}

theorem GlobalTheory.PlaceProj.IsLim.ev (h : IsLim V ρ a M) (N : ℕ) (v : n → C) :
    ∀ᶠ m in Filter.atTop, ∀ i, V.Ge N ((M *ᵥ v - ρ (a m) *ᵥ v) i) := by sorry
