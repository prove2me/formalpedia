-- Prove2me | Theorems.hex_3c.hex_6e.Thm_FoundationsML_MultiClass_rademacher_khintchine_kahane_unit_constant_cases
-- name    : FoundationsML.MultiClass.rademacher_khintchine_kahane_unit_constant_cases
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:27.544846+00:00
-- url     : https://prove2.me/theorems/3c6eb901-ba76-5410-a3cb-d8ea93b6c5a6
-- title:
--   Khintchine–Kahane with constant $1$: $(\mathbb E\|\sum\epsilon_iv_i\|^p)^{1/p}\le(\sum\|v_i\|^2)^{1/2}$ for $p\le2$, $\ge$ for $p\ge2$
-- statement:
--   This is the part of the Khintchine–Kahane inequality (A.1) of Lei, Dogan, Zhou and Kloft (Appendix A, Lemma A.1 (a)) in which the constant equals $1$: the upper bound for $1\le p\le2$ and the lower bound for $p\ge2$.
--
--   Let $H$ be a real inner product space, $v_1,\dots,v_n\in H$, and let $\epsilon_1,\dots,\epsilon_n$ be independent Rademacher variables (uniform on $\{\pm1\}$). For $p\ge1$ put
--   $$
--   M_p=\Big(\mathbb E_\epsilon\Big\|\sum_{i=1}^n\epsilon_iv_i\Big\|^p\Big)^{1/p}.
--   $$
--   Then:
--
--   1. if $1\le p\le2$, then $M_p\le\big(\sum_{i=1}^n\|v_i\|^2\big)^{1/2}$;
--   2. if $p\ge2$, then $\big(\sum_{i=1}^n\|v_i\|^2\big)^{1/2}\le M_p$.
--
--   In (A.1), $\min(\sqrt{p-1},1)\,[\sum_i\|v_i\|^2]^{1/2}\le M_p\le\max(\sqrt{p-1},1)\,[\sum_i\|v_i\|^2]^{1/2}$; the two cases above are exactly the inequalities of (A.1) whose constant is $1$. These are the cases used for exponents $q^*\le2$ in the proofs of Corollary 3 and Proposition 7, where $M_{q^*}$ is compared with the second moment.
--
--   **Formalization Note** The expectation over $\epsilon$ is the average over all $2^n$ sign vectors, with $\epsilon_i=1$ when the $i$-th Boolean is true and $-1$ otherwise. The cases of (A.1) with constant $\sqrt{p-1}$ are not part of this statement.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Appendix A, Lemma A.1 (a), eq. (A.1) (the cases with constant 1), pp. 36-37

import Mathlib

namespace FoundationsML.MultiClass

open Finset
theorem rademacher_khintchine_kahane_unit_constant_cases {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    (v : Fin n → H) (p : ℝ) (hp : 1 ≤ p) :
    let M : ℝ := ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool,
      ‖∑ i, (if ε i then (1 : ℝ) else -1) • v i‖ ^ p) ^ (1 / p)
    (p ≤ 2 → M ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2)) ∧ (2 ≤ p → Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤ M) := by sorry

end FoundationsML.MultiClass
