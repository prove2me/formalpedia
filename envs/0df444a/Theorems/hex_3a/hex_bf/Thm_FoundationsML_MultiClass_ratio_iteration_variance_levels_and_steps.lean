-- Prove2me | Theorems.hex_3a.hex_bf.Thm_FoundationsML_MultiClass_ratio_iteration_variance_levels_and_steps
-- name    : FoundationsML.MultiClass.ratio_iteration_variance_levels_and_steps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:14:42.047276+00:00
-- url     : https://prove2.me/theorems/3abf3d01-c591-504b-8ca6-492f089b80c4
-- title:
--   Variance levels $r_{k+1}=C\sqrt{r_k\varepsilon}\wedge1$: closed form and $\sum_{i\le k}\gamma_i\le\frac12$ (Koltchinskii–Panchenko, proof of Theorem 6)
-- statement:
--   The proof of Koltchinskii and Panchenko's Theorem 6 (the ratio-type bound behind their $\gamma$-margin results) runs an iteration over shrinking classes $\mathcal F_k$ with variance levels $r_k$ and margin steps $\gamma_k$. This theorem records the deterministic arithmetic of that iteration.
--
--   Let $C>2/(2^{1/4}-1)$ and $0<\varepsilon\le C^{-4}$. Define
--   $$
--   r_0=1,\qquad r_{k+1}=\min\big\{C\sqrt{r_k\,\varepsilon},\,1\big\}\quad(k\ge0).
--   $$
--   Then, with $q=C\sqrt\varepsilon$:
--
--   1. **(closed form)** $r_k=q^{\,2(1-2^{-k})}$ for every $k\ge0$;
--   2. **(margin steps)** $\gamma_k:=\sqrt{\varepsilon/r_k}=C^{-1}q^{\,2^{-k}}=C^{2^{-k}-1}\varepsilon^{2^{-k-1}}$;
--   3. **(total step)** for every $k\le\log_2\log_2\varepsilon^{-1}$,
--   $$
--   \gamma_0+\gamma_1+\cdots+\gamma_k\le\frac12 .
--   $$
--
--   Part 3 guarantees that the shrinking margins $\delta_k=\delta(1-\gamma_0-\cdots-\gamma_{k-1})$ stay in $(\delta/2,\delta]$ throughout the iteration. In the paper this follows from $\sum_{i\le k}\gamma_i\le C^{-1}(C\sqrt\varepsilon)^{2^{-k}}\big(1-(C\sqrt\varepsilon)^{2^{-k}}\big)^{-1}$.
--
--   **Formalization Note** Fractional powers are real powers (`Real.rpow`), and $2^{-k}$ is written $((2:\mathbb R)^k)^{-1}$. The bound $\varepsilon\le C^{-4}$ is the paper's standing assumption; it implies $C\sqrt\varepsilon<1$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 3, proof of Theorem 6, p. 12: r_0 := 1, r_{k+1} = C sqrt(r_k eps) min 1; r_k = (C sqrt eps)^{2(1-2^{-k})}; gamma_k := sqrt(eps/r_k) = C^{2^{-k}-1} eps^{2^{-k-1}}; sum_{i<=k} gamma_i <= 1/2 for eps <= C^{-4}, C > 2(2^{1/4}-1)^{-1}, k <= log_2 log_2 eps^{-1}

import Mathlib

namespace FoundationsML.MultiClass

open Real
theorem ratio_iteration_variance_levels_and_steps (C ε : ℝ) (hC : 2 / ((2 : ℝ) ^ ((1 : ℝ) / 4) - 1) < C) (hε0 : 0 < ε)
    (hεC : ε ≤ (C ^ 4)⁻¹) (r : ℕ → ℝ) (hr0 : r 0 = 1)
    (hr : ∀ k, r (k + 1) = min (C * Real.sqrt (r k * ε)) 1) :
    (∀ k : ℕ, r k = (C * Real.sqrt ε) ^ (2 * (1 - ((2 : ℝ) ^ k)⁻¹))) ∧
    (∀ k : ℕ, Real.sqrt (ε / r k) = C⁻¹ * (C * Real.sqrt ε) ^ (((2 : ℝ) ^ k)⁻¹)) ∧
    (∀ k : ℕ, (k : ℝ) ≤ Real.logb 2 (Real.logb 2 (1 / ε)) →
      ∑ i ∈ Finset.range (k + 1), Real.sqrt (ε / r i) ≤ 1 / 2) := by sorry

end FoundationsML.MultiClass
