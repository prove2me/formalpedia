-- Prove2me | solution 1 for QuantumDivergenceSynchronization.kahler_sign_cancellation_opposite
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:40:54.712853+00:00
-- url     : https://prove2.me/submissions/b94b9ab8-cd28-4d7e-88ee-b34c905cb7a3

theorem solution (s1 s2 : Int)
    (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) :
    (s1 * s2 = -1 → (s1 + s2) * (s1 + s2) = 0) ∧
    (s1 = s2 → (s1 + s2) * (s1 + s2) = 4) := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> exact ⟨by omega, by omega⟩
