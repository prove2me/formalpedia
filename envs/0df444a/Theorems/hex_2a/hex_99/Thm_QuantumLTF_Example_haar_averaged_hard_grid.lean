-- Prove2me | Theorems.hex_2a.hex_99.Thm_QuantumLTF_Example_haar_averaged_hard_grid
-- name    : QuantumLTF.Example.haar_averaged_hard_grid
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-03T10:37:09.113835+00:00
-- url     : https://prove2.me/theorems/2a99833a-9a46-5027-87cc-1848e91f8fca
-- title:
--   A common rotation bounds the mean grid disagreement of hard halfspaces
-- statement:
--   There is a single rotation of the hard sign hypercube for which the mean over directed neighboring pairs of their discretized Gaussian disagreement is at most 64ε/√(d+1). This holds for every grid size. To choose the rotation, average over the orthogonal group. At each nonzero grid point the expected disagreement across an edge equals the Gaussian disagreement of the unrotated edge. The origin contributes zero, and Lemma 5.5 bounds each Gaussian edge disagreement.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Lemma 5.5 and Remark 5.13, PDF pp. 77 and 80. Common-rotation strengthening for arbitrary finite grids.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_2a.hex_83.Def_QuantumLTF_Example_LowerModel

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example Classical

theorem QuantumLTF.Example.haar_averaged_hard_grid (d : ℕ) (hd : 1 ≤ d) (ε : ℝ)
    (hε : 0 < ε) (hεmax : ε ≤ 1 / (8 * Real.pi)) (q : ℕ) :
    ∃ R : EuclideanSpace ℝ (Fin (d+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d+1)),
      ((∑ z : SignString d, ∑ i : Fin d, ∑ x : Qubits ((d+1)*q),
        if ltf (R (hardWeight d ε z)) 0 (gridPoint x) ≠
            ltf (R (hardWeight d ε (Function.update z i (!(z i))))) 0 (gridPoint x)
        then gridWeight x / (∑ y : Qubits ((d+1)*q), gridWeight y) else 0) /
        ((Fintype.card (SignString d) : ℝ) * (d : ℝ))) ≤
          64 * ε / (((d+1 : ℕ) : ℝ) ^ (1/4 : ℝ))^2 := by sorry
