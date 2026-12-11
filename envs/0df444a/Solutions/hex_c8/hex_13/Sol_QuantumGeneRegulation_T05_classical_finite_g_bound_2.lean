-- Prove2me | solution 2 for QuantumGeneRegulation.T05_classical_finite_g_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:03:46.804329+00:00
-- url     : https://prove2.me/submissions/a34151f1-3841-47e6-a984-2d674e708e80

import Theorems.hex_e8.hex_8d.Thm_QuantumGeneRegulation_T04_classical_finite_g_identity
import Theorems.hex_47.hex_98.Thm_QuantumGeneRegulation_sq_nonneg

open QuantumGeneRegulation

theorem solution (a s : Int) :
    a * ((1 + s) * (1 + s)) ≤ (a + 1) * (a + s * s) := by
  have h := T04_classical_finite_g_identity a s
  have hsq : 0 ≤ (a - s) * (a - s) := sq_nonneg (a - s)
  omega
