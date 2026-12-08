-- Prove2me | Theorems.hex_45.hex_67.Thm_FreeProbCore_pauli_symplectic_alternating_and_sym
-- name    : FreeProbCore.pauli_symplectic_alternating_and_sym
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:56:18.91647+00:00
-- url     : https://prove2.me/theorems/4567d6d8-3b26-597b-8ab9-82949dbcbfbd
-- title:
--   Pauli symplectic alternating and sym: Theorem 2 (Universal Arbitrary-Qubit Pauli Symplectic Alternating & Symmetry Laws):
-- statement:
--   Theorem 2 (Universal Arbitrary-Qubit Pauli Symplectic Alternating & Symmetry Laws):
--       For EVERY qubit count n : Nat and ALL binary Pauli strings (x, z), (x', z') : Fin n -> Bool:
--         (a) Self-commutation (alternating): sympForm x z x z = 0;
--         (b) Symmetry: sympForm x z x' z' = sympForm x' z' x z!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FreeProbCore.pauli_symplectic_alternating_and_sym` from `lean/FreeProbCore.lean` (`ARR-2026-7B10MGCZ808B4TNQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Free-Probability Certificates for Sparse Random Hamiltonians, Non-Crossing Cumulant Bijections, and Spiked Spectral Phase Transit", AIRR.SCIENCE record ARR-2026-7B10MGCZ808B4TNQ, https://airr.science/papers/ARR-2026-7B10MGCZ808B4TNQ/ (DOI: 10.5281/zenodo.24646473) â€” lean/FreeProbCore.lean#L59-L80

import Definitions.hex_84.hex_79.Def_FreeProbCore_8B4TNQ

open FreeProbCore

theorem FreeProbCore.pauli_symplectic_alternating_and_sym {n : Nat} (x z x' z' : Fin n → Bool) :
    sympForm x z x z = 0 ∧ sympForm x z x' z' = sympForm x' z' x z := by sorry
