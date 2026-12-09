-- Prove2me | solution 1 for OneillCenterVortexKnCerts.thm3_k4_quaternionic_exact_discriminant_and_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:39:54.409663+00:00
-- url     : https://prove2.me/submissions/3254f851-f504-4588-845e-547910ecc2c6

theorem solution :
    Nat.beq (447 * 447 - 11577) (8 * 23529) = true ∧
    Nat.blt 11577 (143 * 143) = true ∧
    Nat.blt (107 * 107) 11577 = true ∧
    Nat.blt 11577 (108 * 108) = true ∧
    Nat.blt (447 - 108) (128 * 3) = true ∧
    Nat.blt (128 * 2) (447 - 108) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
