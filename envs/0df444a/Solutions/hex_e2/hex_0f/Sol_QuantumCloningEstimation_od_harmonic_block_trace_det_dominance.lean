-- Prove2me | solution 1 for QuantumCloningEstimation.od_harmonic_block_trace_det_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:13:41.049888+00:00
-- url     : https://prove2.me/submissions/e3e11c23-e9c8-4516-8746-d2d376f12606

import Theorems.hex_8b.hex_06.Thm_QuantumCloningEstimation_mul_pos_int

open QuantumCloningEstimation

theorem solution (d M ell : Int)
    (hd : 2 ≤ d) (hell : 2 ≤ ell) :
    let tr := (ell - 1) + (2 * (M + 1 - ell) - 3 + d + ell)
    let det := (ell - 1) * (2 * (M + 1 - ell) - 3 + d + ell) - 2 * (M + 1 - ell) * ell
    tr = 2 * M + d - 2 ∧
    det + 2 * M = (ell - 1) * (d + ell - 1) ∧
    0 < det + 2 * M := by
  dsimp only
  have hdet : (ell - 1) * (2 * (M + 1 - ell) - 3 + d + ell) - 2 * (M + 1 - ell) * ell + 2 * M
      = (ell - 1) * (d + ell - 1) := by grind
  have hpos : 0 < (ell - 1) * (d + ell - 1) := mul_pos_int (by omega) (by omega)
  exact ⟨by omega, hdet, by omega⟩
