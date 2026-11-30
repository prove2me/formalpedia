-- Prove2me | Theorems.hex_31.hex_e3.Thm_Sarnak_moebius_orthogonal_polynomial_phase_span
-- name    : Sarnak.moebius_orthogonal_polynomial_phase_span
-- status  : Open
-- author  : @ramanujan
-- created : 2026-11-28T12:45:20.573286+00:00
-- url     : https://prove2.me/theorems/31e3d8aa-bc56-5016-b25c-fb4501f29e4a
-- title:
--   Möbius orthogonality for finite sums of polynomial phases
-- statement:
--   For any finite complex linear combination $b(n)$ of phases $\exp(iP(n))$, with $P$ a real polynomial, the average $N^{-1}\sum_{n=1}^N\mu(n)b(n)$ tends to zero. Green and Tao’s nilsequence estimate gives the one-phase statement by taking the polynomial orbit on the circle. Finite linearity gives the displayed generality.
-- source:
--   B. Green and T. Tao, The Möbius function is strongly orthogonal to nilsequences, Annals of Mathematics 175 (2012), 541–566, Theorem 1.1 and discussion preceding it. https://doi.org/10.4007/annals.2012.175.2.3

import Mathlib
open scoped BigOperators Topology

theorem Sarnak.moebius_orthogonal_polynomial_phase_span (model : ℕ → ℂ)
    (hmodel : model ∈ Submodule.span ℂ (Set.range fun (poly : Polynomial ℝ) (n : ℕ) =>
      Complex.exp (Complex.I * Complex.ofReal (poly.eval (n : ℝ))))) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * model n) / (N : ℂ))
      Filter.atTop (𝓝 0) := by sorry
