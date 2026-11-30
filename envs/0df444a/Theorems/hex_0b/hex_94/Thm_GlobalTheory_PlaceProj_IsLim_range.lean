-- Prove2me | Theorems.hex_0b.hex_94.Thm_GlobalTheory_PlaceProj_IsLim_range
-- name    : GlobalTheory.PlaceProj.IsLim.range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:02:32.839689+00:00
-- url     : https://prove2.me/theorems/0b944905-6661-5368-bd11-499659aeffa5
-- title:
--   Is Lim: range
-- statement:
--   The Is Lim construction uses the range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L545-L625
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L545-L625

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

theorem GlobalTheory.PlaceProj.IsLim.range [IsAlgClosed C] {d : ℕ} [NeZero d] (h : IsLim V ρ a M) (hρ : ∀ x i j, V.Ge 0 (ρ x i j))
    (em : ZMod d → O →+* C) (hint : ∀ a x, V.Ge 0 (em a x))
    (hfr : ∀ a x, V.MM (em (a + 1) x - em a x ^ V.l))
    (hsep : ∀ a a', a ≠ a' → ∃ x, V.v (em a x - em a' x) = 0) (ε : O) (hε : ∃ y, ε * ε - ε = (V.l : O) * y)
    (hε1 : ∀ a, V.MM (em a ε - 1)) (hεP : ∀ x : O, (∀ a, V.MM (em a x)) → ∃ y, ε * x = (V.l : O) * y)
    (ha : ∀ m, ∃ y, a m * a m - a m = (V.l : O) ^ m * y) (ha0 : ∀ m, ∃ y, a m - ε = (V.l : O) * y)
    (U : Submodule C (n → C)) (hU : ∀ t v, (∀ x, ρ x *ᵥ v = em t x • v) → v ∈ U) (v : n → C) : M *ᵥ v ∈ U := by sorry
