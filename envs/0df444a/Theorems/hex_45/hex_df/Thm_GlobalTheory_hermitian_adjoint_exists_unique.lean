-- Prove2me | Theorems.hex_45.hex_df.Thm_GlobalTheory_hermitian_adjoint_exists_unique
-- name    : GlobalTheory.hermitian_adjoint_exists_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T22:55:20.893836+00:00
-- url     : https://prove2.me/theorems/45dfca44-4fc4-4b33-979f-a9c4a0063759
-- title:
--   Global Theory: hermitian adjoint exists unique
-- statement:
--   The Global Theory construction uses the hermitian adjoint exists unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianAdjointExistsUniqueOfPosDef.lean#L7-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianAdjointExistsUniqueOfPosDef.lean#L7-L48

import Mathlib
import Definitions.hex_90.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianAdjointExistsUniqueOfPosDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open GlobalTheory

theorem GlobalTheory.hermitian_adjoint_exists_unique :
    ∀ (A C : Type) [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
      (ipA : A →ₗ[ℂ] A →ₗ⋆[ℂ] ℂ) (ip : C →ₗ[ℂ] C →ₗ⋆[ℂ] ℂ),
      (∀ x y, ip x y = conj (ip y x)) → (∀ x, x ≠ 0 → 0 < (ip x x).re) →
      ∀ (io : C →ₗ[ℂ] A) (u : A), ∃! x : C, ∀ y, ip y x = ipA (io y) u := by sorry
