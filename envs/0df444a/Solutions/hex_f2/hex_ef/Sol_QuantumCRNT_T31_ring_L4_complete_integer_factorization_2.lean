-- Prove2me | solution 2 for QuantumCRNT.T31_ring_L4_complete_integer_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:41:25.013435+00:00
-- url     : https://prove2.me/submissions/aba57ae9-e831-469e-96fe-a1908c0649f3

theorem solution (lam s : Int) :
    (lam + s) * (lam * lam + 5 * s * lam + 12 * (s * s)) =
    lam * lam * lam + 6 * s * (lam * lam) + 17 * (s * s) * lam + 12 * (s * s * s) := by
  simp only [Int.add_mul, Int.mul_add]
  have a1 : lam * (lam * lam) = lam * lam * lam := by ac_rfl
  have a2 : lam * (5 * s * lam) = 5 * (s * (lam * lam)) := by ac_rfl
  have a3 : lam * (12 * (s * s)) = 12 * ((s * s) * lam) := by ac_rfl
  have a4 : s * (5 * s * lam) = 5 * ((s * s) * lam) := by ac_rfl
  have a5 : s * (12 * (s * s)) = 12 * (s * s * s) := by ac_rfl
  have a6 : 6 * s * (lam * lam) = 6 * (s * (lam * lam)) := by ac_rfl
  have a7 : 17 * (s * s) * lam = 17 * ((s * s) * lam) := by ac_rfl
  rw [a1, a2, a3, a4, a5, a6, a7]
  omega
