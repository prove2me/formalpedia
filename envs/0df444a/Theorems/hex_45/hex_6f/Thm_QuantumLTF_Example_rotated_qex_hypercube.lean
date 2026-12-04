-- Prove2me | Theorems.hex_45.hex_6f.Thm_QuantumLTF_Example_rotated_qex_hypercube
-- name    : QuantumLTF.Example.rotated_qex_hypercube
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-03T09:52:19.259162+00:00
-- url     : https://prove2.me/theorems/456fd18e-cb53-5ee5-aa18-4bb36a6523f5
-- title:
--   Rotated hard family for every finite Gaussian example grid
-- statement:
--   For every grid size and error tolerance in Theorem 5.12, there is one hypercube of unit normals and one valid example-oracle extension for each normal. If two halfspaces in this family have Gaussian disagreement at most twice the target error, their hidden strings differ in at most one sixteenth of the coordinates. The mean operator-norm distance between neighboring oracle extensions is at most \(32\sqrt{\varepsilon}/n^{1/4}\). A common random rotation preserves the Gaussian distances and bounds the average disagreement seen by any fixed grid.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.12 and Remark 5.13, PDF pp. 78–80. The common rotation extends the finite-grid bound in the remark to arbitrary grid sizes.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_2a.hex_83.Def_QuantumLTF_Example_LowerModel

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example Classical

theorem QuantumLTF.Example.rotated_qex_hypercube (n : ℕ) (hn : 2 ≤ n) (ε : ℝ)
    (hε : 0 < ε) (hεmax : ε ≤ 1 / (8 * Real.pi)) (q : ℕ) :
    ∃ (w : SignString (n-1) → EuclideanSpace ℝ (Fin n))
      (U : SignString (n-1) → Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ),
      (∀ z, ‖w z‖ = 1 ∧ IsQEX (q := q) (w z) (U z)) ∧
      (∀ z z', disagree (ltf (w z) 0) (ltf (w z') 0) ≤ 2*ε →
        (hamming z z' : ℝ) ≤ ((n-1 : ℕ) : ℝ)/16) ∧
      ((∑ z : SignString (n-1), ∑ i : Fin (n-1),
          specNorm (U z - U (Function.update z i (!(z i))))) /
        ((Fintype.card (SignString (n-1)) : ℝ) * ((n-1 : ℕ) : ℝ))) ≤
          32 * Real.sqrt ε / (n : ℝ) ^ (1/4 : ℝ) := by sorry
