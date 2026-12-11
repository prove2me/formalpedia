-- Prove2me | solution 1 for QuantumEcology.T18_closed_form_total_biomass_algebra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:17:41.383342+00:00
-- url     : https://prove2.me/submissions/916b9e59-627c-42bd-aff5-5166a1012260

theorem solution (r0 r2 rperp2 L0 rL g0 gp X rP : Int)
    (heq1 : r0 * (r0 * X + rP) = 2 * r0 * (L0 - g0 * r0))
    (heq2 : r0 * rP = 2 * rL - (2 * g0 + X) * r2 - 2 * gp * rperp2) :
    (r0 * r0 - r2) * X = 2 * r0 * L0 - 2 * rL - 2 * g0 * (r0 * r0 - r2) + 2 * gp * rperp2 := by
  have h1 : r0 * (r0 * X + rP) = (r0 * r0) * X + r0 * rP := by
    rw [Int.mul_add, Int.mul_assoc]
  rw [h1, heq2] at heq1
  simp only [Int.add_mul, Int.sub_mul, Int.mul_sub] at heq1 ⊢
  have pa : 2 * r0 * (g0 * r0) = 2 * g0 * (r0 * r0) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have pc : X * r2 = r2 * X := Int.mul_comm X r2
  rw [pa, pc] at heq1
  omega
