-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.drg_1x1_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:07:30.951164+00:00
-- url     : https://prove2.me/submissions/d68c024b-1d73-47eb-b6c6-3e857597cef9

import Theorems.hex_2d.hex_1e.Thm_DrgBannaiItoQuantumRicci_mul_ge_mul_of_ge

open DrgBannaiItoQuantumRicci

theorem solution (v k a1 : Int) (hv : v ≥ 4) (hk : k ≥ 2) :
    (a1 * v + 4) < (2 * k + a1) * v := by
  have h1 : 2 * k * v ≥ 4 * 4 := mul_ge_mul_of_ge (by omega : 2 * k ≥ 4) hv (by omega) (by omega)
  have heq : (2 * k + a1) * v - (a1 * v + 4) = 2 * k * v - 4 := by grind
  omega
