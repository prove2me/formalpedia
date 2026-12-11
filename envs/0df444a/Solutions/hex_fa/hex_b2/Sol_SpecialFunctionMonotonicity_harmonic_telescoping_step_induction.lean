-- Prove2me | solution 1 for SpecialFunctionMonotonicity.harmonic_telescoping_step_induction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:10:27.426424+00:00
-- url     : https://prove2.me/submissions/29c7bafb-2744-47e6-8509-2d943c74bf4d

import Mathlib
import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity
theorem solution (f : Nat → Int) :
    ∀ n : Nat,
      telescopeStepSum f n = f 0 - f n ∧
      ((∀ k, k < n → 0 < f k - f (k + 1)) → 1 ≤ n → f n < f 0) := by
  have h1 : ∀ n, telescopeStepSum f n = f 0 - f n := by
    intro n
    induction n with
    | zero => simp [telescopeStepSum]
    | succ n ih => simp only [telescopeStepSum, ih]; ring
  have h2 : ∀ n, (∀ k, k < n → 0 < f k - f (k + 1)) → 1 ≤ n → f n < f 0 := by
    intro n
    induction n with
    | zero => intro _ h; omega
    | succ n ih =>
      intro h _
      have hn := h n (Nat.lt_succ_self n)
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simpa using hn
      · have := ih (fun k hk => h k (Nat.lt_succ_of_lt hk)) hpos
        omega
  exact fun n => ⟨h1 n, h2 n⟩
