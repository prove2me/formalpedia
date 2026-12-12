-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_dnn_vector_coloring_decomp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:02:17.249737+00:00
-- url     : https://prove2.me/submissions/a93c54c9-60ee-415e-aa66-31f1f277f4f8

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (N D Q M_edge M_nonedge : Int)
    (_hD : 0 < D) (hDN : D < N) (hQ : 0 < Q)
    (hedge : (N - D) * M_edge ≤ -D * Q)
    (hnon : M_nonedge ≤ Q) :
    (N - D) * Q - (N - D) * Q = 0 ∧
    0 ≤ (N - D) * Q - N * Q - (N - D) * M_edge ∧
    0 ≤ (N - D) * Q - (N - D) * M_nonedge := by
  refine ⟨by omega, ?_, ?_⟩
  · have hsub : (N - D) * Q - N * Q = -D * Q := by
      rw [Int.sub_mul, Int.neg_mul]; omega
    omega
  · have h1 : 0 ≤ N - D := by omega
    have h2 : 0 ≤ Q - M_nonedge := by omega
    have h3 : 0 ≤ (N - D) * (Q - M_nonedge) := Int.mul_nonneg h1 h2
    rw [Int.mul_sub] at h3
    have _ := hQ
    omega
