-- Prove2me | Theorems.hex_29.hex_6a.Thm_FoundationsML_MultiClass_gaussian_khintchine_kahane_unit_constant_cases
-- name    : FoundationsML.MultiClass.gaussian_khintchine_kahane_unit_constant_cases
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:57:32.657502+00:00
-- url     : https://prove2.me/theorems/296a432a-51ea-4e35-94d9-162ce4d1d2a8
-- title:
--   Gaussian Khintchine–Kahane with constant $1$: $(\mathbb E\|\sum g_iv_i\|^p)^{1/p}\le(\sum\|v_i\|^2)^{1/2}$ for $p\le2$, $\ge$ for $p\ge2$
-- statement:
--   This is the Gaussian form of the Khintchine–Kahane inequality (A.1) of Lei, Dogan, Zhou and Kloft (Appendix A, Lemma A.1 (a)) in the cases where the constant equals $1$. The lemma states that (A.1) also holds with the Rademacher variables replaced by $N(0,1)$ variables; this Gaussian version is the one used in the paper's Gaussian-complexity estimates (proof of Corollary 3).
--
--   Let $H$ be a real inner product space, $v_1,\dots,v_n\in H$, and let $g_1,\dots,g_n$ be independent standard Gaussian random variables. For $p\ge1$ put
--   $$
--   M_p=\Big(\mathbb E\Big\|\sum_{i=1}^ng_iv_i\Big\|^p\Big)^{1/p}.
--   $$
--   Then:
--
--   1. if $1\le p\le2$, then $M_p\le\big(\sum_{i=1}^n\|v_i\|^2\big)^{1/2}$;
--   2. if $p\ge2$, then $\big(\sum_{i=1}^n\|v_i\|^2\big)^{1/2}\le M_p$.
--
--   In (A.1), $\min(\sqrt{p-1},1)\,[\sum_i\|v_i\|^2]^{1/2}\le M_p\le\max(\sqrt{p-1},1)\,[\sum_i\|v_i\|^2]^{1/2}$; the two cases above are exactly those whose constant is $1$. Case 1 with $p=q^*\le2$ is the estimate that bounds the Gaussian complexity of $\ell_{2,p}$-balls for $p\ge2$.
--
--   **Formalization Note** The Gaussian vector is the product measure $\bigotimes_{i=1}^nN(0,1)$ on $\mathbb R^n$. The cases of (A.1) with constant $\sqrt{p-1}$ are not part of this statement.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Appendix A, Lemma A.1 (a), eq. (A.1), Gaussian case (the cases with constant 1), pp. 36-37

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset
theorem gaussian_khintchine_kahane_unit_constant_cases {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    (v : Fin n → H) (p : ℝ) (hp : 1 ≤ p) :
    let M : ℝ := (∫ g, ‖∑ i, g i • v i‖ ^ p ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ^ (1 / p)
    (p ≤ 2 → M ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2)) ∧ (2 ≤ p → Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤ M) := by sorry

end FoundationsML.MultiClass
