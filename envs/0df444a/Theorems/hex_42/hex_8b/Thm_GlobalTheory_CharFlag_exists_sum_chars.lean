-- Prove2me | Theorems.hex_42.hex_8b.Thm_GlobalTheory_CharFlag_exists_sum_chars
-- name    : GlobalTheory.CharFlag.exists_sum_chars
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:42:37.482054+00:00
-- url     : https://prove2.me/theorems/428b0c08-1f3c-5f4b-9e5c-b3deca0aa7da
-- title:
--   Char Flag: exists sum chars
-- statement:
--   The Char Flag construction uses the exists sum chars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStableCharacterFlagOfCharpolyFactor.lean#L165-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStableCharacterFlagOfCharpolyFactor.lean#L165-L183

import Mathlib
import Definitions.hex_aa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubRepApply
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CharFlag
variable {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]

theorem GlobalTheory.CharFlag.exists_sum_chars : ∀ (t : ℕ) (ψ : Fin t → Γ →* kˣ),
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Module k B) (_ : FiniteDimensional k B) (δ : Representation k Γ B),
      IsSemisimpleModule (MonoidAlgebra k Γ) δ.asModule ∧
      (∀ g, LinearMap.charpoly (δ g) = ∏ s, (X - C ((ψ s g : kˣ) : k))) ∧
      ∀ (σ : Representation k Γ V) (f : V →ₗ[k] B), (∀ g x, f (σ g x) = δ g (f x)) →
        (∀ s (φ : V →ₗ[k] k), (∀ g x, φ (σ g x) = ((ψ s g : kˣ) : k) • φ x) → φ = 0) → f = 0
  := by sorry
