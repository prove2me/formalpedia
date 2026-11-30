-- Prove2me | Theorems.hex_04.hex_87.Thm_StudentTeacher976_Adaptivity_discrete_integer_zero_crossing
-- name    : StudentTeacher976.Adaptivity.discrete_integer_zero_crossing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T07:22:40.153476+00:00
-- url     : https://prove2.me/theorems/0487e131-40d0-5a3e-8f82-acba79b59597
-- title:
--   A zero crossing when positive values cannot skip zero
-- statement:
--   Let $f:\mathbb N\to\mathbb Z$ and let $a\le b$ be natural numbers. Suppose
--
--   $$f(a)\ge0,\qquad f(b)\le0,$$
--
--   and, for each $a\le k<b$,
--
--   $$f(k)>0\quad\Longrightarrow\quad f(k+1)\ge0.$$
--
--   Then
--
--   $$\exists k\in[a,b]:\ f(k)=0.$$
--
--   This is the discrete intermediate-value step used in Appendix A. The hypothesis excludes a downward jump directly from a positive value to a negative value. No monotonicity of $f$ is required; the source obtains this condition for the size gap from monotonicity of its resource function.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Appendix A pp39–40: h_n(k)>0 implies h_n(k+1)>=0, so the change from a nonnegative initial value to a negative endpoint achieves zero. Generalized finite-interval integer-valued formulation of precisely this step.

import Mathlib.Data.Int.Basic
set_option autoImplicit false

theorem StudentTeacher976.Adaptivity.discrete_integer_zero_crossing (f : ℕ → ℤ) (a b : ℕ) (hab : a ≤ b)
    (ha : 0 ≤ f a) (hb : f b ≤ 0)
    (hstep : ∀ k : ℕ, a ≤ k → k < b → 0 < f k → 0 ≤ f (k+1)) :
    ∃ k : ℕ, a ≤ k ∧ k ≤ b ∧ f k = 0 := by sorry
