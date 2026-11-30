-- Prove2me | Theorems.hex_44.hex_16.Thm_StudentTeacher976_Adaptivity_polynomial_conversion_fixed_points
-- name    : StudentTeacher976.Adaptivity.polynomial_conversion_fixed_points
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:16:33.839253+00:00
-- url     : https://prove2.me/theorems/4416598e-1cc5-5dc0-958f-3d44d5b8ed3b
-- title:
--   Exact input-size conversion has polynomially bounded solutions
-- statement:
--   Let $g:\mathbb N\to\mathbb N$ be nondecreasing, and let $\varepsilon>0$. Suppose every positive integer $m$ satisfies
--
--   $$
--   1\le g(m)\le m^{1-\varepsilon}.
--   $$
--
--   There is one natural exponent $d$, chosen before the input length, such that every positive integer $n$ admits a positive integer $k$ with
--
--   $$
--   k\le(n+1)^d,\qquad k=g(nk).
--   $$
--
--   Thus the raw search length $m=nk$ has exactly the source's required query or round count $g(m)=k$, with a polynomial bound in the decision-input length $n$. No encoding-length substitution is made.
--
--   This is the numerical existence and size-bound part of AppendixA. It needs no computability or unboundedness assumption on $g$ and no additional restriction on $\varepsilon$. Polynomial-time computation of the bounded search is a separate step in the verified uniform size-conversion theorem. The conclusion is stated for positive $n$; the uniform converter treats the empty-input case separately.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3 p19 polynomial relation between m and n; AppendixA pp39–40, displayed equation k=g(n*k) and the signed-gap crossing argument. Numerical existence with one polynomial bound; computability and unboundedness are unnecessary for this part.

import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion
set_option autoImplicit false

theorem StudentTeacher976.Adaptivity.polynomial_conversion_fixed_points (g : ℕ → ℕ) (hg : Monotone g)
    (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ m : ℕ, 0 < m → 1 ≤ g m ∧ (g m : ℝ) ≤ (m : ℝ) ^ (1 - ε)) :
    ∃ d : ℕ, ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      0 < k ∧ k ≤ (n + 1) ^ d ∧ k = g (n * k) := by sorry
