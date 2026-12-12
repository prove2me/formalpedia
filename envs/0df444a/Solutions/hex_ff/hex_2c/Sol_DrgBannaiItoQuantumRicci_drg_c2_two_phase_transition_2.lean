-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.drg_c2_two_phase_transition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:07:53.412567+00:00
-- url     : https://prove2.me/submissions/cb3483a3-fb03-494f-9d17-a406e5779f05

import Theorems.hex_2d.hex_1e.Thm_DrgBannaiItoQuantumRicci_mul_ge_mul_of_ge

open DrgBannaiItoQuantumRicci

theorem solution (v k c2 : Int) (hv : v ≥ 5) (hk : k ≥ 2) :
    (4 - 2 * k ≤ 0 ∧ (4 - 2 * k) * v < 4) ∧
    (c2 ≥ 2 → 4 * c2 < ((2 * k) * c2 - 4 * k + 4 * c2) * v) := by
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · have h1 : (2 * k - 4) * v ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have heq : 4 - (4 - 2 * k) * v = (2 * k - 4) * v + 4 := by grind
    omega
  · intro hc2
    have hk2 : 2 * k * (c2 - 2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have h4v : 4 * c2 * (v - 1) ≥ 4 * 2 * 4 :=
      mul_ge_mul_of_ge (by omega : 4 * c2 ≥ 8) (by omega : v - 1 ≥ 4) (by omega) (by omega)
    have hkv : (2 * k * (c2 - 2)) * v ≥ 0 := Int.mul_nonneg hk2 (by omega)
    have heq : ((2 * k) * c2 - 4 * k + 4 * c2) * v - 4 * c2
                 = (2 * k * (c2 - 2)) * v + 4 * c2 * (v - 1) := by grind
    omega
