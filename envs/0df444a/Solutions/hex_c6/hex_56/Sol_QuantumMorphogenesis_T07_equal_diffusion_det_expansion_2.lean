-- Prove2me | solution 2 for QuantumMorphogenesis.T07_equal_diffusion_det_expansion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:19:16.960519+00:00
-- url     : https://prove2.me/submissions/a4107bdf-cb49-457b-b190-d5b563b36542

theorem solution (g1 g2 a b D J k2 : Int) :
    (g1 + D * k2) * (g2 + D * k2) - (a + J * k2) * (b - J * k2) =
    (g1 * g2 - a * b) + (D * (g1 + g2) - J * (b - a)) * k2 + (D * D + J * J) * (k2 * k2) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have h1 : g1 * (D * k2) = D * g1 * k2 := by ac_rfl
  have h2 : D * k2 * g2 = D * g2 * k2 := by ac_rfl
  have h3 : D * k2 * (D * k2) = D * D * (k2 * k2) := by ac_rfl
  have h4 : a * (J * k2) = J * a * k2 := by ac_rfl
  have h5 : J * k2 * b = J * b * k2 := by ac_rfl
  have h6 : J * k2 * (J * k2) = J * J * (k2 * k2) := by ac_rfl
  rw [h1, h2, h3, h4, h5, h6]
  omega
