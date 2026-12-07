-- Prove2me | solution 1 for MindUpload.OrdinalPairing.sharpOrdinalWinBounds
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T09:07:29.536628+00:00
-- url     : https://prove2.me/submissions/64cc81c5-b43a-4ea1-b3c1-c10edd81cca4

import Mathlib.Data.Int.Basic

theorem solution (a0 a1 a2 b0 b1 b2 : ℤ)
    (hn : 0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2)
    (ht : a0+a1+a2 = b0+b1+b2) :
    let feasible := fun k : ℤ =>
      ∃ t00 t01 t02 t10 t11 t12 t20 t21 t22 : ℤ,
        (0 ≤ t00 ∧ 0 ≤ t01 ∧ 0 ≤ t02 ∧ 0 ≤ t10 ∧ 0 ≤ t11 ∧
          0 ≤ t12 ∧ 0 ≤ t20 ∧ 0 ≤ t21 ∧ 0 ≤ t22) ∧
        t00+t01+t02 = a0 ∧ t10+t11+t12 = a1 ∧ t20+t21+t22 = a2 ∧
        t00+t10+t20 = b0 ∧ t01+t11+t21 = b1 ∧ t02+t12+t22 = b2 ∧
        t10+t20+t21 = k
    let lower := max 0 (max (a2-b2) (a1+a2-b1-b2))
    let upper := min (a1+a2) (min (b0+b1) (a2+b0))
    (∀ k : ℤ, feasible k → lower ≤ k ∧ k ≤ upper) ∧
      feasible lower ∧ feasible upper := by
  intro feasible lower upper
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hn
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨t00, t01, t02, t10, t11, t12, t20, t21, t22, hp, e1, e2, e3, e4, e5, e6, hk⟩
    simp only [lower, upper]
    omega
  · -- minimal wins
    obtain ⟨t22, q1, q2, q3⟩ : ∃ m, m ≤ a2 ∧ m ≤ b2 ∧ (m = a2 ∨ m = b2) := ⟨min a2 b2, by omega⟩
    obtain ⟨t20, r1, r2, r3⟩ : ∃ m, m ≤ a2 - t22 ∧ m ≤ b0 ∧ (m = a2 - t22 ∨ m = b0) := ⟨min (a2 - t22) b0, by omega⟩
    obtain ⟨t12, s1, s2, s3⟩ : ∃ m, m ≤ a1 ∧ m ≤ b2 - t22 ∧ (m = a1 ∨ m = b2 - t22) := ⟨min a1 (b2 - t22), by omega⟩
    obtain ⟨t11, u1, u2, u3⟩ : ∃ m, m ≤ a1 - t12 ∧ m ≤ b1 - (a2 - t22 - t20) ∧ (m = a1 - t12 ∨ m = b1 - (a2 - t22 - t20)) := ⟨min (a1 - t12) (b1 - (a2 - t22 - t20)), by omega⟩
    refine ⟨b0 - (a1 - t12 - t11) - t20, b1 - t11 - (a2 - t22 - t20), b2 - t12 - t22, a1 - t12 - t11, t11, t12, t20, a2 - t22 - t20, t22, ?_⟩
    simp only [lower]
    omega
  · obtain ⟨t21, q1, q2, q3⟩ : ∃ m, m ≤ a2 ∧ m ≤ b1 ∧ (m = a2 ∨ m = b1) := ⟨min a2 b1, by omega⟩
    obtain ⟨t20, r1, r2, r3⟩ : ∃ m, m ≤ a2 - t21 ∧ m ≤ b0 ∧ (m = a2 - t21 ∨ m = b0) := ⟨min (a2 - t21) b0, by omega⟩
    obtain ⟨t10, s1, s2, s3⟩ : ∃ m, m ≤ a1 ∧ m ≤ b0 - t20 ∧ (m = a1 ∨ m = b0 - t20) := ⟨min a1 (b0 - t20), by omega⟩
    obtain ⟨t11, u1, u2, u3⟩ : ∃ m, m ≤ a1 - t10 ∧ m ≤ b1 - t21 ∧ (m = a1 - t10 ∨ m = b1 - t21) := ⟨min (a1 - t10) (b1 - t21), by omega⟩
    refine ⟨b0 - t10 - t20, b1 - t11 - t21, b2 - (a1 - t10 - t11) - (a2 - t21 - t20), t10, t11, a1 - t10 - t11, t20, t21, a2 - t21 - t20, ?_⟩
    simp only [upper]
    omega
