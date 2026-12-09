-- Prove2me | solution 1 for MagneticMedianPlatonic.thm4_odd_wheel_real_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:00:10.194872+00:00
-- url     : https://prove2.me/submissions/eebd619b-15e5-47b9-9d8f-05183f79fece

theorem solution (m : Nat) (s : Nat → Int)
    (hunit : s 0 = 1 ∨ s 0 = -1)
    (hstep : ∀ j, s (j + 1) = -s j)
    (hwrap : s (2 * m + 1) = s 0) : False := by
  have hpow : ∀ k : Nat, s (2 * k) = s 0 ∧ s (2 * k + 1) = -s 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      exact hstep 0
    | succ k ih =>
      have h1 : s (2 * (k + 1)) = s 0 := by
        have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [this, hstep, ih.2]
        omega
      have h2 : s (2 * (k + 1) + 1) = -s 0 := by
        rw [hstep, h1]
      exact ⟨h1, h2⟩
  have hodd := (hpow m).2
  omega
