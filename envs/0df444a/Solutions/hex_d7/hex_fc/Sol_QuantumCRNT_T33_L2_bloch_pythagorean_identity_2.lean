-- Prove2me | solution 2 for QuantumCRNT.T33_L2_bloch_pythagorean_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:41:58.147043+00:00
-- url     : https://prove2.me/submissions/d724fe7c-dfde-4c37-833f-b5f6ce894907

theorem solution (k Om g : Int) :
    (g + 3 * k) * (g + 3 * k) + (16 * (Om * Om) - (g - k) * (g - k)) =
    8 * (2 * (Om * Om) + k * g + k * k) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have h1 : g * (3 * k) = 3 * (k * g) := by ac_rfl
  have h2 : 3 * k * g = 3 * (k * g) := by ac_rfl
  have h3 : 3 * k * (3 * k) = 9 * (k * k) := by ac_rfl
  have h4 : g * k = k * g := by ac_rfl
  rw [h1, h2, h3, h4]
  omega
