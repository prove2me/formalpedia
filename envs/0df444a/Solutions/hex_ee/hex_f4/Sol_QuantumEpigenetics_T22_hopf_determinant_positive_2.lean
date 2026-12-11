-- Prove2me | solution 2 for QuantumEpigenetics.T22_hopf_determinant_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:04:31.233058+00:00
-- url     : https://prove2.me/submissions/b62ed072-2e72-4622-a3ac-4690ca975d36

theorem solution (g w : Int) (hosc : g * g < 4 * (w * w)) :
    0 < 4 * (w * w) - g * g := by
  omega
