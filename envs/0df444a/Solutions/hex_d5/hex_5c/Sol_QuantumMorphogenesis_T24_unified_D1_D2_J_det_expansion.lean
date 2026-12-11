-- Prove2me | solution 1 for QuantumMorphogenesis.T24_unified_D1_D2_J_det_expansion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:23:43.84596+00:00
-- url     : https://prove2.me/submissions/2b696c3b-a7a1-4d02-b25f-0c3861386303

theorem solution (g1 g2 a b D1 D2 J k2 : Int) :
    (g1 + D1 * k2) * (g2 + D2 * k2) - (a + J * k2) * (b - J * k2) =
    (g1 * g2 - a * b) + (D1 * g2 + D2 * g1 - J * (b - a)) * k2 + (D1 * D2 + J * J) * (k2 * k2) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have h1 : g1 * (D2 * k2) = D2 * g1 * k2 := by ac_rfl
  have h2 : D1 * k2 * g2 = D1 * g2 * k2 := by ac_rfl
  have h3 : D1 * k2 * (D2 * k2) = D1 * D2 * (k2 * k2) := by ac_rfl
  have h4 : a * (J * k2) = J * a * k2 := by ac_rfl
  have h5 : J * k2 * b = J * b * k2 := by ac_rfl
  have h6 : J * k2 * (J * k2) = J * J * (k2 * k2) := by ac_rfl
  rw [h1, h2, h3, h4, h5, h6]
  omega
