-- Prove2me | solution 2 for QuantumMorphogenesis.T33_a0_exact_rational_eta_crit_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:26:02.582207+00:00
-- url     : https://prove2.me/submissions/d1c69956-4a8e-4730-bae4-c7e0969e5e2f

theorem solution (g b : Int) :
    let A := b * b - 4 * (g * g)
    let B := -4 * g * b
    A * (4 * g * b) + B * (b * b - 4 * (g * g)) = 0 := by
  dsimp only
  have h1 : -4 * g * b * (b * b - 4 * (g * g)) = -((b * b - 4 * (g * g)) * (4 * g * b)) := by
    have t1 : -4 * g * b = -(4 * g * b) := by simp only [Int.neg_mul]
    rw [t1, Int.neg_mul]
    ac_rfl
  rw [h1]
  omega
