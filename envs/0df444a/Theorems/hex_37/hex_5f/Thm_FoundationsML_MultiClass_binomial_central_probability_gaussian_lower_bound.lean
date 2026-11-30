-- Prove2me | Theorems.hex_37.hex_5f.Thm_FoundationsML_MultiClass_binomial_central_probability_gaussian_lower_bound
-- name    : FoundationsML.MultiClass.binomial_central_probability_gaussian_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:50:55.050641+00:00
-- url     : https://prove2.me/theorems/375f5de3-5f05-5cd4-90de-6060e391033b
-- title:
--   $\binom{n}{k}2^{-n}\ge c\,n^{-1/2}e^{-n(1-2k/n)^2}$ for $|1-2k/n|\le2^{-1/2}$ (Koltchinskii–Panchenko, Eq. (2.11))
-- statement:
--   There is an absolute constant $c>0$ such that for all integers $0<k<n$ with
--
--   $$
--   \Big|1-\frac{2k}{n}\Big|\le\frac1{\sqrt2},
--   $$
--
--   the binomial probability satisfies
--
--   $$
--   \binom nk2^{-n}\ \ge\ \frac{c}{\sqrt n}\,\exp\Big(-n\Big(1-\frac{2k}n\Big)^2\Big).
--   $$
--
--   Writing $k=k_0=n/2-\delta n$, so that $1-2k/n=2\delta$, this is Eq. (2.11) of Koltchinskii and Panchenko:
--
--   $$
--   \binom{n}{k_0}2^{-n}\ge c\,n^{-1/2}\exp(-4n\delta^2).
--   $$
--
--   They use it in the proof of Proposition 1 to show that the probability that a sum of $n$ fair signs falls a distance $\delta n$ below its mean is at least of Gaussian order. This lower bound shows that the $\delta^{-1}R_n(\mathcal F)$ term of their margin bound (Theorem 2) cannot be improved.
--
--   **Formalization Note** The constant obtained is $c=\sqrt{\pi}\,\sqrt2\,/(e/\sqrt2)^2$, from Mathlib's two-sided Stirling bounds $\sqrt\pi\le n!/(\sqrt{2n}(n/e)^n)\le e/\sqrt2$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 2, proof of Proposition 1, p. 10, Stirling bounds (2.10) and Eq. (2.11) with k0 = n/2 - delta n

import Mathlib

namespace FoundationsML.MultiClass

theorem binomial_central_probability_gaussian_lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 0 < k → k < n →
    |1 - 2 * (k : ℝ) / n| ≤ 1 / Real.sqrt 2 →
    c / Real.sqrt n * Real.exp (-(n : ℝ) * (1 - 2 * (k : ℝ) / n) ^ 2) ≤ (n.choose k : ℝ) / 2 ^ n := by sorry

end FoundationsML.MultiClass
