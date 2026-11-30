-- Prove2me | solution 1 for FrozenGapPeriodThree.period_three_xxy
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:49:42.382477+00:00
-- url     : https://prove2.me/submissions/5720ac4d-4da3-4a12-b5b0-82cc8bf453c8

import Mathlib

/-!
# Period-three `XXY` closure test

For a common block map `x ↦ (A x + B) / D`, the chronological word `X X Y` has numerator
`A^2 B_X + A D B_X + D^2 B_Y` and defect `D^3 - A^3 = (D - A) Φ₃`, `Φ₃ = D^2 + D A + A^2`.
Main result (`period_three_xxy`): if `A`, `D` are coprime, `b₁ ≠ b₂` and
`|b₂ - b₁| < Φ₃`, then `D^3 - A^3 ∤ A^2 b₁ + A D b₁ + D^2 b₂`.

Proof.  The numerator is `Φ₃ b₁ + D^2 (b₂ - b₁)`; divisibility by `D^3 - A^3` gives
`Φ₃ ∣ D^2 (b₂ - b₁)`, and `Φ₃ = A^2 + D (D + A)` is coprime to `D`, so `Φ₃ ∣ b₂ - b₁`, forcing
`b₂ = b₁` by the size bound.
-/

namespace FrozenGapPeriodThree

/-- `Φ₃(D, A)` is coprime to `D` when `A` is. -/
theorem phi3_coprime (A D : ℤ) (hcop : IsCoprime A D) :
    IsCoprime (D ^ 2 + D * A + A ^ 2) D := by
  obtain ⟨u, v, huv⟩ := hcop.pow_left (m := 2)
  exact ⟨u, v - u * (D + A), by linear_combination huv⟩

/-- **Period-three `XXY` exclusion.** -/
theorem period_three_xxy (A D b₁ b₂ : ℤ) (hcop : IsCoprime A D) (hne : b₁ ≠ b₂)
    (hsize : |b₂ - b₁| < D ^ 2 + D * A + A ^ 2) :
    ¬ (D ^ 3 - A ^ 3) ∣ A ^ 2 * b₁ + A * D * b₁ + D ^ 2 * b₂ := by
  intro h
  have hΦ : (D ^ 2 + D * A + A ^ 2) ∣ A ^ 2 * b₁ + A * D * b₁ + D ^ 2 * b₂ :=
    (Dvd.intro_left (D - A) (by ring)).trans h
  have hsplit : A ^ 2 * b₁ + A * D * b₁ + D ^ 2 * b₂ =
      (D ^ 2 + D * A + A ^ 2) * b₁ + D ^ 2 * (b₂ - b₁) := by ring
  rw [hsplit] at hΦ
  have h2 : (D ^ 2 + D * A + A ^ 2) ∣ D ^ 2 * (b₂ - b₁) :=
    (dvd_add_right (dvd_mul_right _ _)).mp hΦ
  have h3 : (D ^ 2 + D * A + A ^ 2) ∣ b₂ - b₁ :=
    ((phi3_coprime A D hcop).pow_right (n := 2)).dvd_of_dvd_mul_left h2
  have h4 := Int.eq_zero_of_abs_lt_dvd h3 hsize
  exact hne (by linarith)

/-- Non-vacuity: `A = 3`, `D = 4`, `b₁ = 1`, `b₂ = 2` (`Φ₃ = 37`). -/
example : IsCoprime (3 : ℤ) 4 ∧ (1 : ℤ) ≠ 2 ∧ |(2 : ℤ) - 1| < 4 ^ 2 + 4 * 3 + 3 ^ 2 :=
  ⟨⟨-1, 1, by norm_num⟩, by norm_num, by norm_num⟩

/-- The divisibility hypothesis can hold when `b₁ = b₂` is allowed, so `b₁ ≠ b₂` is needed:
`A = 1`, `D = 2`, `b₁ = b₂ = 7` gives `7 ∣ 7 · 7`. -/
example : ((2 : ℤ) ^ 3 - 1 ^ 3) ∣ 1 ^ 2 * 7 + 1 * 2 * 7 + 2 ^ 2 * 7 := ⟨7, by norm_num⟩

end FrozenGapPeriodThree

theorem solution (A D b₁ b₂ : ℤ) (hcop : IsCoprime A D) (hne : b₁ ≠ b₂)
    (hsize : |b₂ - b₁| < D ^ 2 + D * A + A ^ 2) :
    ¬ (D ^ 3 - A ^ 3) ∣ A ^ 2 * b₁ + A * D * b₁ + D ^ 2 * b₂ :=
  FrozenGapPeriodThree.period_three_xxy A D b₁ b₂ hcop hne hsize
