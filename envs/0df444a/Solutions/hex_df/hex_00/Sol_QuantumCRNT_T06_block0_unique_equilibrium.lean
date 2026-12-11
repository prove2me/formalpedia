-- Prove2me | solution 1 for QuantumCRNT.T06_block0_unique_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:35:23.658261+00:00
-- url     : https://prove2.me/submissions/728d11d6-f8cc-4b84-bd6c-fb6627adc56c

theorem solution (kp km g : Int) :
    (-kp) * km + km * kp = 0 ∧
    3 * (kp * km) + (-2 * g - 3 * km) * kp + g * kp + g * kp = 0 ∧
    g * kp + (-2 * g) * kp + g * kp = 0 := by
  have h1 : km * kp = kp * km := by ac_rfl
  have h2 : (-2 * g - 3 * km) * kp = -2 * (g * kp) - 3 * (kp * km) := by
    simp only [Int.sub_mul]
    have a : -2 * g * kp = -2 * (g * kp) := by ac_rfl
    have b : 3 * km * kp = 3 * (kp * km) := by ac_rfl
    rw [a, b]
  have h3 : (-2 * g) * kp = -2 * (g * kp) := by ac_rfl
  have h4 : (-kp) * km = -(kp * km) := Int.neg_mul kp km
  refine ⟨?_, ?_, ?_⟩
  · rw [h4, h1]; omega
  · rw [h2]; omega
  · rw [h3]; omega
