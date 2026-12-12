-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.drg_c2_two_phase_transition
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:02:32.52853+00:00
-- url     : https://prove2.me/submissions/683bf5f9-4e80-4563-b7c2-004275e33bbb


theorem solution (v k c2 : Int) (hv : v ≥ 5) (hk : k ≥ 2) :
    (4 - 2 * k ≤ 0 ∧ (4 - 2 * k) * v < 4) ∧
    (c2 ≥ 2 → 4 * c2 < ((2 * k) * c2 - 4 * k + 4 * c2) * v) := by
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · have h := Int.mul_le_mul_of_nonneg_right (show 4 - 2 * k ≤ 0 by omega) (show (0:Int) ≤ v by omega)
    rw [Int.zero_mul] at h
    omega
  · intro hc
    have h0 : 0 ≤ k * (c2 - 2) := Int.mul_nonneg (by omega) (by omega)
    have e0 : k * (c2 - 2) = k * c2 - 2 * k := by grind
    have e3 : 2 * k * c2 = 2 * (k * c2) := by grind
    have hP : 0 ≤ 2 * k * c2 - 4 * k + 4 * c2 := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left hv hP
    have e2 : (2 * k * c2 - 4 * k + 4 * c2) * 5 = 10 * (k * c2) - 20 * k + 20 * c2 := by grind
    first | omega | grind
