-- Prove2me | solution 1 for QuantumMorphogenesis.T06_bloch_sphere_strictly_inward
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:19:00.329066+00:00
-- url     : https://prove2.me/submissions/7a0b4b32-fc5a-453c-9694-685bba3769e3

import Theorems.hex_33.hex_cb.Thm_QuantumMorphogenesis_mul_nonneg_int
import Theorems.hex_b5.hex_1b.Thm_QuantumMorphogenesis_mul_pos_int
import Theorems.hex_08.hex_24.Thm_QuantumMorphogenesis_sq_nonneg_int

open QuantumMorphogenesis

theorem solution (z z0 S gp gz : Int)
    (hgp : 0 ≤ gp) (hgz : 0 < gz) (hz : z * z ≤ S * S) (hz0 : z0 * z0 < S * S) :
    -(2 * gp * (S * S - z * z)) - gz * ((z - z0) * (z - z0) + (S * S - z0 * z0)) < 0 := by
  have p1 : 0 ≤ 2 * gp * (S * S - z * z) := mul_nonneg_int (by omega) (by omega)
  have p2 : 0 ≤ (z - z0) * (z - z0) := sq_nonneg_int (z - z0)
  have p3 : 0 < gz * ((z - z0) * (z - z0) + (S * S - z0 * z0)) := mul_pos_int hgz (by omega)
  omega
