-- Prove2me | Theorems.hex_15.hex_7e.Thm_HKOT23_FiniteSampler_local_support_tensor
-- name    : HKOT23.FiniteSampler.local_support_tensor
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:28:10.214595+00:00
-- url     : https://prove2.me/theorems/157e5541-b875-55ba-9e74-f9086a479316
-- title:
--   Tensor factorization of local special unitaries
-- statement:
--   Any unitary commuting with the full operator algebra on the complement of a register factors as a unitary on the register tensored with identity.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_04.hex_c8.Def_ConstGapCircuits_quantumGroups
import Theorems.hex_14.hex_f2.Thm_HKOT23_FiniteSampler_complement_matrix_commutant

set_option autoImplicit false
set_option linter.all false

open Matrix ConstGapCircuits HKOT23.FiniteSampler
open scoped Kronecker

theorem HKOT23.FiniteSampler.local_support_tensor (n : ℕ) (S : Finset (Fin n)) :
    ∃ E : ConstGapCircuits.Qubits n ≃ (S → Fin 2) × ((↑(Sᶜ : Finset (Fin n)) : Set (Fin n)) → Fin 2),
      (∀ x, (E x).1 = (fun i => x i.1) ∧ (E x).2 = (fun i => x i.1)) ∧
      ∀ U : ConstGapCircuits.SU n, U ∈ ConstGapCircuits.localUnitary S →
        ∃ A : Matrix.unitaryGroup (S → Fin 2) ℂ,
          Matrix.reindex E E U.val = A.val ⊗ₖ (1 : Matrix ((↑(Sᶜ : Finset (Fin n)) : Set (Fin n)) → Fin 2) ((↑(Sᶜ : Finset (Fin n)) : Set (Fin n)) → Fin 2) ℂ) := by sorry
