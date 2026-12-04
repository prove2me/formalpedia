-- Prove2me | Theorems.hex_1b.hex_cf.Thm_GlobalTheory_LevNorm_exists_unitary_int_of_component
-- name    : GlobalTheory.LevNorm.exists_unitary_int_of_component
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:33:56.385057+00:00
-- url     : https://prove2.me/theorems/1bcf1241-b230-5309-a57d-c9e695d6eff8
-- title:
--   Lev Norm: exists unitary int of component
-- statement:
--   The Lev Norm construction uses the exists unitary int of component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitaryIntegralOfSplitPlaceComponent.lean#L84-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitaryIntegralOfSplitPlaceComponent.lean#L84-L150

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_89.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitaryIntegralOfSplitPlaceComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.LevNorm

theorem GlobalTheory.LevNorm.exists_unitary_int_of_component {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type}
    [∀ Q, Field (k Q)] {r : ∀ Q, S →+* k Q} (Z : PlaceSys A S P k r) (σ : A →+* A) (hσ : ∀ a, σ (σ a) = a)
    (hS : ∀ a ∈ S, σ a ∈ S) (n : ℕ) (G : GL (Fin n) S)
    (hG : cT σ ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
      = ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A))
    (Q Q' : P) (hQ : σ (Z.e Q) = Z.e Q') (hne : Q ≠ Q') (y : GL (Fin n) (Z.O Q)) :
    ∃ u : GL (Fin n) S, bc S.subtype u ∈ UJ σ ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) ∧
      bc (Z.pO Q) u = y ∧ ∀ Q'', Q'' ≠ Q → Q'' ≠ Q' → bc (Z.pO Q'') u = 1 := by sorry
