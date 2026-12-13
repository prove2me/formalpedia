-- Prove2me | solution 1 for MindUpload.CountReplicates.exactThreeBoundedCountMoments
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:15:28.281676+00:00
-- url     : https://prove2.me/submissions/7354748e-e188-4325-831b-10e44ff35998

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib
theorem solution (U S Q : ℤ) :
    (∃ x y z : ℤ, 0 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ U ∧
      x + y + z = S ∧ x^2 + y^2 + z^2 = Q) ↔
    (∃ m d : ℤ, 0 ≤ m ∧ m ≤ U ∧ 0 ≤ d ∧ d ≤ S - 3*m ∧
      d ≤ 2*U - S + m ∧ 2 ∣ S - m - d ∧
      d^2 = 2*(Q - m^2) - (S - m)^2) := by
  constructor
  · rintro ⟨x, y, z, h0, h1, h2, h3, rfl, rfl⟩
    exact ⟨x, z - y, h0, by omega, by omega, by omega, by omega, ⟨y, by ring⟩, by ring⟩
  · rintro ⟨m, d, h0, h1, h2, h3, h4, ⟨k, hk⟩, h5⟩
    refine ⟨m, k, k + d, h0, by omega, by omega, by omega, by omega, ?_⟩
    have hS : S = m + 2 * k + d := by omega
    subst hS
    nlinarith [h5]
