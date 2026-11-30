-- Prove2me | Theorems.hex_09.hex_b6.Thm_GlobalTheory_PlaceProj_seq_zero
-- name    : GlobalTheory.PlaceProj.seq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:07:18.787378+00:00
-- url     : https://prove2.me/theorems/09b62692-5866-5943-b22e-382aca107015
-- title:
--   Place Proj: seq zero
-- statement:
--   The Place Proj construction uses the seq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L499-L512
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L499-L512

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

theorem GlobalTheory.PlaceProj.seq_zero {ε : O} (ha : ∀ m, ∃ y, a m * a m - a m = (V.l : O) ^ m * y) (ha0 : ∀ m, ∃ y, a m - ε = (V.l : O) * y)
    (ψ : O →+* C) (hψ : ∀ x, V.Ge 0 (ψ x)) (h : V.MM (ψ ε)) (m : ℕ) : V.Ge m (ψ (a m) - 0) := by sorry
