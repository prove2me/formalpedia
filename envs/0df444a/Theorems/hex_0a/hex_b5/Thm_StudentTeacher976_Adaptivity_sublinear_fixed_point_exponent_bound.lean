-- Prove2me | Theorems.hex_0a.hex_b5.Thm_StudentTeacher976_Adaptivity_sublinear_fixed_point_exponent_bound
-- name    : StudentTeacher976.Adaptivity.sublinear_fixed_point_exponent_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T06:08:39.804746+00:00
-- url     : https://prove2.me/theorems/0ab59d49-eaa8-5c7a-8dff-834813313bd6
-- title:
--   Exponent bound at every positive sublinear fixed point
-- statement:
--   Let $g:\mathbb N\to\mathbb N$ be any function and let $\varepsilon>0$ be real. Assume the positive-input upper bound
--
--   $$
--   g(s)\le s^{1-\varepsilon}\qquad(s\ge1).
--   $$
--
--   If positive integers $n,k$ satisfy the source exact fixed-point equation
--
--   $$
--   k=g(nk),
--   $$
--
--   then
--
--   $$
--   k\le n^{(1-\varepsilon)/\varepsilon}.
--   $$
--
--   This is the quantitative size bound at a positive zero of Appendix A's signed gap. It applies to every such fixed point for an arbitrary function satisfying the upper bound. Monotonicity, computational uniformity and a positive lower bound on $g$ are not hypotheses of this numerical lemma.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, AppendixA pp39–40, h_n(k)=g(n*k)-k and the sublinear quotient estimate. Derived quantitative estimate at an actual positive zero, with only the upper-bound hypothesis retained.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false

theorem StudentTeacher976.Adaptivity.sublinear_fixed_point_exponent_bound (g : ℕ→ℕ) (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → (g s : ℝ)≤(s : ℝ)^(1-ε))
    (n k : ℕ) (hn : 0<n) (hk : 0<k) (hfix : k=g (n*k)) :
    (k : ℝ)≤(n : ℝ)^((1-ε)/ε) := by sorry
