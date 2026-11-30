-- Prove2me | Theorems.hex_15.hex_c9.Thm_FoundationsML_MultiClass_binomial_entropy_factor_sharp_bound
-- name    : FoundationsML.MultiClass.binomial_entropy_factor_sharp_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:35:46.978688+00:00
-- url     : https://prove2.me/theorems/15c9c098-91fa-51be-b8f2-b2d19d3c2aa1
-- title:
--   $(1-x)^{1-x}(1+x)^{1+x}\le4^{x^2}$ for all $|x|<1$, with sharp constant (strengthening of Koltchinskii–Panchenko's $e^{2x^2}$ for $|x|<2^{-1/2}$)
-- statement:
--   In the proof of their Proposition 1 (the lower bound showing that the factor $\frac1\delta R_n(\mathcal F)$ in their margin bounds cannot be improved), Koltchinskii and Panchenko estimate central binomial probabilities by Stirling's formula. They use the elementary bounds
--   $$
--   e^{x^2}\le(1-x)^{1-x}(1+x)^{1+x}\le e^{2x^2}\qquad\text{for }|x|<2^{-1/2}.
--   $$
--   The upper bound holds on the whole interval $(-1,1)$, with the better and optimal constant $2\log2<2$:
--
--   1. for every real $x$ with $|x|<1$,
--   $$
--   (1-x)^{1-x}(1+x)^{1+x}\ \le\ 4^{x^2}=e^{(2\log2)\,x^2};
--   $$
--   2. the constant cannot be improved, since $(1-x)^{1-x}(1+x)^{1+x}\to4$ as $x\to1^-$.
--
--   In particular, the estimate (2.11), $\binom{n}{k_0}2^{-n}\ge cn^{-1/2}\exp(-4n\delta^2)$ with $k_0=n/2-\delta n$, holds for every $\delta<1/2$, not only for $\delta<2^{-3/2}$. This range of $\delta$ is the one used later in the proof, where $\gamma_k\le1/2$.
--
--   **Formalization Note** Powers are real powers (`Real.rpow`). The limit is taken along $x\to1$ from the left (`𝓝[<] 1`).
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 2, proof of Proposition 1, p. 10, after (2.11): 'exp(x^2) <= (1-x)^{1-x}(1+x)^{1+x} <= exp(2x^2) for x < 2^{-1/2}'; strengthened upper bound valid on the whole interval (-1,1)

import Mathlib

namespace FoundationsML.MultiClass

open Real Filter Topology
theorem binomial_entropy_factor_sharp_bound :
    (∀ x : ℝ, |x| < 1 → (1 - x) ^ (1 - x) * (1 + x) ^ (1 + x) ≤ (4 : ℝ) ^ (x ^ 2)) ∧
    Tendsto (fun x : ℝ => (1 - x) ^ (1 - x) * (1 + x) ^ (1 + x)) (𝓝[<] 1) (𝓝 4) := by sorry

end FoundationsML.MultiClass
