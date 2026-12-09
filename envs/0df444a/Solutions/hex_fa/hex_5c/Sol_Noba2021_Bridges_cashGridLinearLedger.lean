-- Prove2me | solution 1 for Noba2021.Bridges.cashGridLinearLedger
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:35:04.768539+00:00
-- url     : https://prove2.me/submissions/1b232365-bf48-4f78-b134-36d1d5a353e7

import Mathlib
set_option autoImplicit false

theorem solution (A f : ℕ → ℝ) (a x C D : ℝ)
    (h₀ : A 0 ≤ |x|) (hf₀ : 0 ≤ f 0) (hf : ∀ i, f i ≤ a^2/4)
    (h : ∀ i, a*(A (i+1)-A i) ≤ f (i+1)-f i + C+D)
    (ha : 0 < a) :
    ∀ i, A i ≤ |x|+a/4+(i:ℝ)*(C+D)/a := by
  have H (i : ℕ) : a*A i ≤ a*|x| + f i + (i:ℝ)*(C+D) := by
    induction i with
    | zero => simp only [Nat.cast_zero,zero_mul,add_zero]; linarith [mul_le_mul_of_nonneg_left h₀ ha.le]
    | succ i ih =>
      have hh := h i
      push_cast
      linarith
  intro i
  have hh : A i * a ≤ a*|x|+f i+(i:ℝ)*(C+D) := by simpa only [mul_comm (A i) a] using H i
  rw [← le_div_iff₀ ha] at hh
  apply hh.trans
  rw [div_le_iff₀ ha]
  have hdiv : ((i:ℝ)*(C+D)/a)*a = (i:ℝ)*(C+D) := div_mul_cancel₀ _ ha.ne'
  calc
    _ ≤ a*|x| + a^2/4 + (i:ℝ)*(C+D) := by linarith [hf i]
    _ = _ := by rw [add_mul,hdiv]; ring
