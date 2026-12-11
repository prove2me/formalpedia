-- Prove2me | solution 1 for QuantumSynapticPlasticity.T22_cubic_endpoint_signs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:51:46.303683+00:00
-- url     : https://prove2.me/submissions/66bf2452-b868-45c5-b9e6-a447ee1b9a89

import Theorems.hex_cb.hex_e9.Thm_QuantumSynapticPlasticity_mul_pos_int
import Theorems.hex_60.hex_6b.Thm_QuantumSynapticPlasticity_sq_pos_of_ne_zero

open QuantumSynapticPlasticity

theorem solution (a gp w : Int) (ha : 0 < a) (hgp : 0 < gp) (hw : w ≠ 0) :
    0 < a * gp ∧ -(w * w) < 0 := by
  have h1 : 0 < a * gp := mul_pos_int ha hgp
  have h2 : 0 < w * w := sq_pos_of_ne_zero w hw
  refine ⟨by omega, by omega⟩
