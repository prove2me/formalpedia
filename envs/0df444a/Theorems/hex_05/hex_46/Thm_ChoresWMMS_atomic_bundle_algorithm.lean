-- Prove2me | Theorems.hex_05.hex_46.Thm_ChoresWMMS_atomic_bundle_algorithm
-- name    : ChoresWMMS.atomic_bundle_algorithm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:27:10.366438+00:00
-- url     : https://prove2.me/theorems/05469fa1-8863-59e3-98a0-c15d92648d79
-- title:
--   Lemma 4 algorithm: some whole-atomic-bundle allocation from any WMMS partitions is $f(\alpha)$-WMMS
-- statement:
--   This is the algorithmic statement of Lemma 4 (Section 6, p. 21; Appendix D.1, p. 35). The paper describes the algorithm as follows: "It considers all allocations where the four atomic bundles are allocated whole, without being divided, and chooses the allocation that minimizes the unfairness ratio. It is somewhat surprising that this simple algorithm achieves the optimal WMMS approximation ratio for any weight distribution."
--
--   Let two agents $a_1,a_2$ have positive weights with $w_1=\alpha w_2$, $\alpha\ge1$, and nonnegative additive costs. Let $\{B_1,B_2\}$ be **any** WMMS-defining partition of $a_1$ and $\{C_1,C_2\}$ **any** WMMS-defining partition of $a_2$. These partitions determine the four atomic bundles
--   $$
--   X_{j,k}=B_j\cap C_k\qquad(j,k\in\{1,2\}).
--   $$
--   Then there is an allocation that gives each atomic bundle whole to one agent, i.e. it is determined by a map $g:\{1,2\}^2\to\{a_1,a_2\}$ with $X_{j,k}\mapsto g(j,k)$, such that
--
--   $$
--   v_i(A_i)\le f(\alpha)\,\mathrm{WMMS}_i\qquad(i=1,2),
--   $$
--
--   where $f$ is the optimal curve of Theorem 6. The allocation can be chosen among the candidates of Table 9 (allocations 1, 2, 6, 7 and 8).
--
--   Since $f(\alpha)$ is also the worst-case optimum (Lemma 3), restricting to atomic-bundle allocations built from arbitrary WMMS-defining partitions loses nothing in the worst case.
--
--   **Formalization Note** A partition of $M$ into two bundles is a map `M → Fin 2`, and `IsWMMSDefining I i B` is the platform's WMMS-defining predicate. The allocation is `fun e => g (B e) (C e)`. `twoAgentFormula α` is $f(\alpha)$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 6, proof sketch of Lemma 4, p. 21 ('It considers all allocations where the four atomic bundles are allocated whole ... this simple algorithm achieves the optimal WMMS approximation ratio for any weight distribution') and Appendix D.1, pp. 35-37, Tables 8-9.

import Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent

namespace ChoresWMMS

open Finset

theorem atomic_bundle_algorithm (α : ℝ) (hα : 1 ≤ α) {M : Type} [Fintype M] [DecidableEq M]
    (I : Instance (Fin 2) M) (hI : I.Valid) (hw : I.w 0 = α * I.w 1)
    (B C : M → Fin 2) (hBd : IsWMMSDefining I 0 B) (hCd : IsWMMSDefining I 1 C) :
    ∃ g : Fin 2 → Fin 2 → Fin 2,
      IsApproxWMMS I (twoAgentFormula α) (fun e => g (B e) (C e)) := by sorry

end ChoresWMMS
