-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.dual_polar_all_six_types_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:26:40.681745+00:00
-- url     : https://prove2.me/submissions/284622a5-84b7-443d-8c93-99f589632e4a

import Theorems.hex_2d.hex_1e.Thm_DrgBannaiItoQuantumRicci_mul_ge_mul_of_ge

open DrgBannaiItoQuantumRicci

theorem solution (q Qe k : Int) (hq : q ≥ 2) (hQe : Qe ≥ 1) (hk : k ≥ 2) :
    let a1 := Qe - 1
    let c2 := q + 1
    let f4c (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f4c (Qe - 1) = (a1 + 4) * c2 + 2 * k * (q - 1) ∧
    f4c (-1)     = f4c (Qe - 1) + 4 * Qe ∧
    f4c (Qe - 1) > (a1 + 4) * c2 ∧
    f4c (-1)     > (a1 + 4) * c2 := by
  dsimp only
  have hkq : k * (q - 1) ≥ 2 := mul_ge_mul_of_ge hk (by omega : q - 1 ≥ 1) (by omega) (by omega)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have heq : 4 * ((Qe - 1) * (Qe - 1) - (Qe - 1) * (Qe - 1)) + (2 * k + (Qe - 1)) * (q + 1)
               - 4 * k + 4 * (q + 1) - ((Qe - 1) + 4) * (q + 1) = 2 * (k * (q - 1)) := by grind
    omega
  · have heq : 4 * ((-1) * (-1) - (Qe - 1) * (-1)) + (2 * k + (Qe - 1)) * (q + 1)
               - 4 * k + 4 * (q + 1) - ((Qe - 1) + 4) * (q + 1) = 2 * (k * (q - 1)) + 4 * Qe := by grind
    omega
