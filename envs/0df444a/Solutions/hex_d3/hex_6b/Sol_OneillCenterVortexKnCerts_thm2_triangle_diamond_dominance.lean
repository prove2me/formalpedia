-- Prove2me | solution 1 for OneillCenterVortexKnCerts.thm2_triangle_diamond_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:39:37.082833+00:00
-- url     : https://prove2.me/submissions/11de6945-3001-459d-a21c-6303f1b0267f

theorem solution :
    Nat.blt 11 (3 * 9) = true ∧
    Nat.blt (3 * 9) (26 * 2) = true ∧
    Nat.blt (5 * 9) (26 * 2) = true ∧
    Nat.blt 26 32 = true ∧
    Nat.beq (25 * 9) (3 * 75) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
