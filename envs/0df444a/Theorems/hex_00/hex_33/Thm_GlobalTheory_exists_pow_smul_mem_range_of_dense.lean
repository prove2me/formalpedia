-- Prove2me | Theorems.hex_00.hex_33.Thm_GlobalTheory_exists_pow_smul_mem_range_of_dense
-- name    : GlobalTheory.exists_pow_smul_mem_range_of_dense
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:48:51.511786+00:00
-- url     : https://prove2.me/theorems/003326d2-5b9b-594f-a923-7fa66004f71d
-- title:
--   Global Theory: exists pow smul mem range of dense
-- statement:
--   The Global Theory construction uses the exists pow smul mem range of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L587-L596
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L587-L596

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GenericFreeness
variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {R} {A₀ : Type*} [CommRing A₀] [Algebra R A₀] [Algebra.FiniteType R A₀]
  {A : Type*} [CommRing A] [Algebra R A] [Algebra.FiniteType R A] (φ : A₀ →ₐ[R] A)

theorem GlobalTheory.exists_pow_smul_mem_range_of_dense {D : Set (PrimeSpectrum R)} (hD : Dense D)
    (h : ∀ x ∈ D, Function.Surjective (Algebra.TensorProduct.map
      (AlgHom.id x.asIdeal.ResidueField x.asIdeal.ResidueField) φ)) :
    ∃ a : R, a ≠ 0 ∧ ∀ y : A, ∃ (n : ℕ) (x : A₀), φ x = a ^ n • y := by sorry
