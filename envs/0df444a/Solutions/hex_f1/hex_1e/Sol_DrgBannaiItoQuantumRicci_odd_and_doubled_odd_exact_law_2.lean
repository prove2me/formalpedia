-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.odd_and_doubled_odd_exact_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:28:25.996897+00:00
-- url     : https://prove2.me/submissions/9adfa7fe-cb8b-4f75-a5e6-a73cbeaf40ac

import Theorems.hex_2d.hex_1e.Thm_DrgBannaiItoQuantumRicci_mul_ge_mul_of_ge

open DrgBannaiItoQuantumRicci

theorem solution (k v : Int) (hk : k ≥ 3) (hv : v ≥ 10) :
    (4 - 2 * k ≤ -2) ∧
    ((4 - 2 * k) * v < 4) ∧
    (4 - 2 * k < 2 * k) := by
  have h1 : (2 * k - 4) * v ≥ 2 * 10 := mul_ge_mul_of_ge (by omega : 2 * k - 4 ≥ 2) hv (by omega) (by omega)
  have heq : 4 - (4 - 2 * k) * v = (2 * k - 4) * v + 4 := by grind
  omega
