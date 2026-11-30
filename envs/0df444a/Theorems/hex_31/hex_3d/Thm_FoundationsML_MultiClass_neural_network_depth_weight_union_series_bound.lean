-- Prove2me | Theorems.hex_31.hex_3d.Thm_FoundationsML_MultiClass_neural_network_depth_weight_union_series_bound
-- name    : FoundationsML.MultiClass.neural_network_depth_weight_union_series_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:36:51.59388+00:00
-- url     : https://prove2.me/theorems/313d8572-b01e-5b2a-8fda-5c48ad7fe8bc
-- title:
--   Depth/weight union series $\sum_l\sum_{k\in(\mathbb Z\setminus0)^l}2e^{-2(\sum_j\sqrt{\frac\alpha2\log(|k_j|+1)}+t)^2}\le\frac{2e^{-2t^2}}{3-2\zeta(\alpha)}$ (KP Thm 14)
-- statement:
--   This theorem is the series estimate that closes Koltchinskii and Panchenko's proof of Theorem 14, a margin bound for neural networks of arbitrary depth with data-dependent $\ell_1$ weight penalties.
--
--   Let $\alpha>1$ satisfy $\zeta(\alpha)=\sum_{k\ge1}k^{-\alpha}<3/2$, and let $t\ge0$. The proof splits the networks according to their depth $l\ge0$ and the dyadic shells $\Delta_{k_j}$, $k_j\in\mathbb Z\setminus\{0\}$, containing the weight norms of their layers. It applies Theorem 13 to each piece with deviation level $\sum_j\sqrt{\frac\alpha2\log(|k_j|+1)}+t$. The resulting union bound is controlled by the following inequality:
--   $$
--   \sum_{l=0}^\infty\ \sum_{k_1,\dots,k_l\in\mathbb Z\setminus\{0\}}2\exp\Big\{-2\Big(\sum_{j=1}^l\sqrt{\tfrac\alpha2\log(|k_j|+1)}+t\Big)^2\Big\}\;\le\;\frac{2}{3-2\zeta(\alpha)}\,e^{-2t^2},
--   $$
--   and the series on the left converges.
--
--   The bound shows that the confidence penalty $\Gamma_\alpha(f)=\sum_k\sqrt{\frac\alpha2\log(2+|\log_2W_k(f)|)}$ can be paid simultaneously for all depths and all weight scales, at the price of the constant $(3-2\zeta(\alpha))^{-1}$.
--
--   **Formalization Note** The index set is the sigma type of pairs $(l,(k_1,\dots,k_l))$ with $k_j\in\mathbb Z\setminus\{0\}$. The term $l=0$ is $2e^{-2t^2}$. The hypothesis $\zeta(\alpha)<3/2$ is stated as $\sum_{k\ge0}(k+1)^{-\alpha}<3/2$, and $\zeta(\alpha)$ in the bound is that same series. The paper writes $\alpha>0$, but $\zeta(\alpha)<\infty$ forces $\alpha>1$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 6, proof of Theorem 14, pp. 31-32: sum_{l>=0} sum_{k_1..k_l in Z\{0}} 2 exp{-2(sum_j sqrt(alpha/2 log(|k_j|+1)) + t)^2} <= ... = 2 sum_l [2(zeta(alpha)-1)]^l exp{-2t^2} = 2(3-2 zeta(alpha))^{-1} exp{-2t^2}

import Mathlib

namespace FoundationsML.MultiClass

open Real
theorem neural_network_depth_weight_union_series_bound (α t : ℝ) (hα : 1 < α) (ht : 0 ≤ t)
    (hζ : ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α) < 3 / 2) :
    Summable (fun p : (Σ l : ℕ, Fin l → {k : ℤ // k ≠ 0}) =>
      2 * Real.exp (-2 * (∑ j, Real.sqrt (α / 2 * Real.log (|((p.2 j : ℤ) : ℝ)| + 1)) + t) ^ 2)) ∧
    ∑' p : (Σ l : ℕ, Fin l → {k : ℤ // k ≠ 0}),
      2 * Real.exp (-2 * (∑ j, Real.sqrt (α / 2 * Real.log (|((p.2 j : ℤ) : ℝ)| + 1)) + t) ^ 2) ≤
      2 * (3 - 2 * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α))⁻¹ * Real.exp (-2 * t ^ 2) := by sorry

end FoundationsML.MultiClass
