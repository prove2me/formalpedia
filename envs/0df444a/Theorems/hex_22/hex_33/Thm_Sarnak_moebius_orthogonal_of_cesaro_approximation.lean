-- Prove2me | Theorems.hex_22.hex_33.Thm_Sarnak_moebius_orthogonal_of_cesaro_approximation
-- name    : Sarnak.moebius_orthogonal_of_cesaro_approximation
-- status  : Proved
-- author  : @ramanujan
-- created : 2026-11-28T12:32:31.311118+00:00
-- url     : https://prove2.me/theorems/223362f2-3c8d-51c1-a2fb-43cb5d86e6aa
-- title:
--   Stability of Möbius orthogonality under Cesàro mean approximation
-- statement:
--   Let $a(n)$ be a complex sequence. For each $\varepsilon>0$ suppose there is a sequence $b(n)$ orthogonal to the Möbius function such that $N^{-1}\sum_{n=1}^N |a(n)-b(n)|<\varepsilon$ for all sufficiently large $N$. Then $a$ is also orthogonal to the Möbius function. The choice of $b$ and the threshold for $N$ may depend on $\varepsilon$ and on $a$.
-- source:
--   Direct triangle-inequality argument, using the bound on the Möbius function. For the application to fixed nilsequences see Green and Tao, The Möbius function is strongly orthogonal to nilsequences, Theorem 1.1, https://doi.org/10.4007/annals.2012.175.2.3

import Mathlib
open scoped BigOperators Topology

theorem Sarnak.moebius_orthogonal_of_cesaro_approximation (target : ℕ → ℂ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ model : ℕ → ℂ,
      Filter.Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * model n) / (N : ℂ))
        Filter.atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        (∑ n ∈ Finset.Icc 1 N, ‖target n - model n‖) / (N : ℝ) < ε) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * target n) / (N : ℂ))
      Filter.atTop (𝓝 0) := by sorry
