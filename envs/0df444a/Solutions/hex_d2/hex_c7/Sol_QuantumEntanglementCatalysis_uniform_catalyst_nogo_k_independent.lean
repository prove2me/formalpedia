-- Prove2me | solution 1 for QuantumEntanglementCatalysis.uniform_catalyst_nogo_k_independent
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:34:00.146784+00:00
-- url     : https://prove2.me/submissions/b7621ea8-2859-4d14-a3f3-49de60d9cfcf

import Theorems.hex_f4.hex_d8.Thm_QuantumEntanglementCatalysis_mul_pos_int

open QuantumEntanglementCatalysis

theorem solution (k Sm_p Sm_q : Int)
    (hk : 1 ≤ k) (hviol : Sm_q < Sm_p) :
    k * Sm_p - k * Sm_q = k * (Sm_p - Sm_q) ∧
    0 < k * (Sm_p - Sm_q) ∧
    0 < 2 * (Sm_p - Sm_q) := by
  have hident : k * Sm_p - k * Sm_q = k * (Sm_p - Sm_q) := by grind
  have hpos : 0 < k * (Sm_p - Sm_q) := mul_pos_int (by omega) (by omega)
  exact ⟨hident, hpos, by omega⟩
