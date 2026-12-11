-- Prove2me | solution 1 for QuantumEntanglementCatalysis.d3_vs_d4_dimensional_phase_transition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:35:52.627531+00:00
-- url     : https://prove2.me/submissions/09d843cc-27da-4b5f-8d6f-6d288a49dd76

import Theorems.hex_f4.hex_d8.Thm_QuantumEntanglementCatalysis_mul_pos_int

open QuantumEntanglementCatalysis

theorem solution (a b : Int)
    (ha : 0 < a) (h2a : 2 * a < b) :
    -- In d = 3, (P_0 + sqrt(16*P_0 - 7*P_0^2))/4 < 1 <=> sqrt(16*P_0 - 7*P_0^2) < 4 - P_0
    -- <=> 16*P_0 - 7*P_0^2 < 16 - 8*P_0 + P_0^2 <=> 8*(2 - P_0)*(1 - P_0) > 0!
    (4 * b - 2 * a) * (4 * b - 2 * a) - (16 * (2 * a) * b - 7 * (2 * a) * (2 * a))
      = 8 * (2 * b - 2 * a) * (b - 2 * a) ∧
    16 * (2 * a) * b - 7 * (2 * a) * (2 * a) < (4 * b - 2 * a) * (4 * b - 2 * a) := by
  have h1 : 0 < 8 * (2 * b - 2 * a) := by omega
  have h2 : 0 < b - 2 * a := by omega
  have hpos : 0 < (8 * (2 * b - 2 * a)) * (b - 2 * a) := mul_pos_int h1 h2
  have hident : (4 * b - 2 * a) * (4 * b - 2 * a) - (16 * (2 * a) * b - 7 * (2 * a) * (2 * a))
      = (8 * (2 * b - 2 * a)) * (b - 2 * a) := by grind
  exact ⟨by grind, by omega⟩
