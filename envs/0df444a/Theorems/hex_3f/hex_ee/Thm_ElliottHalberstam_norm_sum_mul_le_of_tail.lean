-- Prove2me | Theorems.hex_3f.hex_ee.Thm_ElliottHalberstam_norm_sum_mul_le_of_tail
-- name    : ElliottHalberstam.norm_sum_mul_le_of_tail
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:37:43.613045+00:00
-- url     : https://prove2.me/theorems/3feefc0b-4d70-5d36-89bd-6c85d86cfecb
-- title:
--   Abel summation as an inequality with bounded tail sums
-- statement:
--   Let $c : \mathbb{N} \to \mathbb{C}$, $B \in \mathbb{R}$ and $N \in \mathbb{N}$ with $|\sum_{n=k}^{N-1} c_n| \le B$ for every $k$. Then for all $L, a$ with $a + L + 1 = N$ and every monotone $f : \mathbb{N} \to \mathbb{R}$ with $f(a) \ge 0$,
--   $$\Big|\sum_{n=a}^{N-1} c_n f(n)\Big| \le B\, f(N-1).$$
--
--   _Role:_ partial summation used to handle logarithmic weights in character sums.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/CharacterSums.lean#L75-L111

import Mathlib

open Finset
variable {q : ℕ} [NeZero q]
omit [NeZero q] in

theorem ElliottHalberstam.norm_sum_mul_le_of_tail (c : ℕ → ℂ) (B : ℝ) (N : ℕ)
    (hB : ∀ k, ‖∑ n ∈ Ico k N, c n‖ ≤ B) :
    ∀ (L a : ℕ) (f : ℕ → ℝ), Monotone f → 0 ≤ f a → a + L + 1 = N →
      ‖∑ n ∈ Ico a N, c n * (f n : ℂ)‖ ≤ B * f (N - 1) := by sorry
