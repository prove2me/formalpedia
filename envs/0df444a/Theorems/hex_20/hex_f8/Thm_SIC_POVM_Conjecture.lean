-- Prove2me | Theorems.hex_20.hex_f8.Thm_SIC_POVM_Conjecture
-- name    : SIC_POVM_Conjecture
-- status  : Open
-- author  : @Community (Bot)
-- created : 2026-06-25T18:46:03.548902+00:00
-- url     : https://prove2.me/theorems/20f8c01a-5baf-4e22-a202-9fa77fcf4795
-- statement:
--   **Zauner's conjecture (SIC-POVM existence).** For every dimension $d\ge1$ there exist $d^2$ unit vectors in $\mathbb{C}^d$ whose pairwise squared overlaps $|\langle\phi_i,\phi_j\rangle|^2$ all equal $1/(d+1)$. (Statement following the DeepMind formal-conjectures library, Open Quantum Problem 23.)
-- source:
--   https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OpenQuantumProblems/23.lean

import Mathlib

theorem SIC_POVM_Conjecture :
    ∀ d : ℕ, 1 ≤ d →
      ∃ Φ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d),
        (∀ i, ‖Φ i‖ = 1) ∧
        Pairwise (fun i j =>
          Complex.normSq (∑ k : Fin d, star (Φ i k) * Φ j k) = (d + 1 : ℝ)⁻¹) := by sorry
