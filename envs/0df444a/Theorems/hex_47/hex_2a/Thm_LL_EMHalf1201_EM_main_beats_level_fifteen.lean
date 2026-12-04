-- Prove2me | Theorems.hex_47.hex_2a.Thm_LL_EMHalf1201_EM_main_beats_level_fifteen
-- name    : LL_EMHalf1201.EM_main_beats_level_fifteen
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T12:39:36.259479+00:00
-- url     : https://prove2.me/theorems/472ab930-f674-5fa5-8c6b-4958e081c824
-- title:
--   Euler-Maclaurin main term beats the remainder on the box, conductor 15
-- statement:
--   Let $q=15$ and $\chi$ a primitive Dirichlet character modulo $q$. For every $s$ with $\tfrac12\le\Re s<1$ and $0<\Im s\le1$, $\frac{|s||s+1|}{12}\,q^{-\Re s}\,\frac{\sum_{a=1}^{q}|\chi(a)|(3+a/q)^{-\Re s-1}}{\Re s+1}<\Bigl|q^{-s}\sum_{a=1}^{q}\chi(a)\bigl(\sum_{n<3}(n+a/q)^{-s}+\frac{(3+a/q)^{1-s}}{s-1}+\frac{(3+a/q)^{-s}}{2}+\frac{s(3+a/q)^{-s-1}}{12}\bigr)\Bigr|$. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, https://arxiv.org/abs/1305.2897, Section 4.6, page 56; Euler-Maclaurin remainder after H. M. Edwards, Riemann's Zeta Function, Chapter 6

import Mathlib

open Complex

namespace LL_EMHalf1201
variable {q : ℕ} [NeZero q] in
theorem EM_main_beats_level_fifteen (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 15) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by sorry
end LL_EMHalf1201
