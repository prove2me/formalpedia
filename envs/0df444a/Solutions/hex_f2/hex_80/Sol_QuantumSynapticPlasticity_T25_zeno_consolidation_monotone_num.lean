-- Prove2me | solution 1 for QuantumSynapticPlasticity.T25_zeno_consolidation_monotone_num
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:52:36.239479+00:00
-- url     : https://prove2.me/submissions/708730ed-43b6-4fd8-a11f-f6ce5d6a8dde

import Theorems.hex_7c.hex_0b.Thm_QuantumSynapticPlasticity_diff_sq
import Theorems.hex_cb.hex_e9.Thm_QuantumSynapticPlasticity_mul_pos_int

open QuantumSynapticPlasticity

theorem solution (a z D : Int) (ha : 0 < a) (hz : 0 ≤ z) (hlt : z < D) :
    0 < a * (D * D - z * z) := by
  rw [diff_sq D z]
  exact mul_pos_int ha (mul_pos_int (by omega) (by omega))
