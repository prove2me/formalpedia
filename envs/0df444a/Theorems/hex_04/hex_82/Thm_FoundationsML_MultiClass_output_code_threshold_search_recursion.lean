-- Prove2me | Theorems.hex_04.hex_82.Thm_FoundationsML_MultiClass_output_code_threshold_search_recursion
-- name    : FoundationsML.MultiClass.output_code_threshold_search_recursion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:32:49.305482+00:00
-- url     : https://prove2.me/theorems/0482aae1-000d-5739-88f0-12b0cff00307
-- title:
--   Sorted threshold search for $F(\theta)=D\cdot\mathbf 1-1$: $\Phi(r+1)=\Phi(r)-r(D_r-D_{r+1})$ and $\theta_0=D_r-\Phi(r)/r$ (Crammer–Singer, Sec. 6.2, Eqs. (38)–(40))
-- statement:
--   This justifies the $O(k\log k)$ algorithm of Crammer and Singer (Section 6.2, Figure 3) for solving the reduced quadratic program of continuous output-code learning.
--
--   Let $k\ge1$ and let $D_1\ge D_2\ge\dots\ge D_k$ be sorted reals. Put
--
--   $$
--   F(\theta)=\sum_{u=1}^k\min(\theta,D_u),\qquad \Phi(r)=1-\big[F(D_1)-F(D_r)\big]\quad(1\le r\le k)
--   $$
--
--   (Eq. (38)). Then:
--
--   1. $\Phi(1)=1$;
--   2. **(Eq. (39))** for $1\le r<k$, $\ \Phi(r+1)=\Phi(r)-r\,(D_r-D_{r+1})$;
--   3. **(Eq. (40))** if $1\le r\le k$, $\Phi(r)>0$, and either $r=k$ or $\Phi(r+1)\le0$, then $\theta_0=D_r-\Phi(r)/r$ solves
--   $$
--   F(\theta_0)=\sum_{u=1}^kD_u-1,
--   $$
--   with $\theta_0<D_r$ and, if $r<k$, $D_{r+1}\le\theta_0$;
--   4. such an index $r$ always exists, so the loop "while $\Phi(r+1)>0$: $r\leftarrow r+1$" of Figure 3 stops at a valid index.
--
--   Together with the threshold characterization of the optimum ([output_code_reduced_qp_threshold_solution](FoundationsML.MultiClass.output_code_reduced_qp_threshold_solution)), this shows that after sorting $D$, the optimal solution $\nu_r=\min(\theta_0,D_r)$ of the reduced problem is computed by a single linear scan.
--
--   **Formalization Note** The sorted vector is a function $D:\mathbb N\to\mathbb R$ whose values on $1,\dots,k$ are nonincreasing; the paper's sentinel $D_{k+1}=-\infty$ is replaced by the alternative $r=k$.
-- source:
--   Crammer and Singer, On the Learnability and Design of Output Codes for Multiclass Problems, COLT 2000, https://www.learningtheory.org/colt2000/papers/CrammerSinger.pdf, Section 6.2 (An efficient algorithm for computing the analytic solution), pp. 44-45: potential Phi Eq. (38), recursion Eq. (39), threshold Eq. (40) and the algorithm of Figure 3

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem output_code_threshold_search_recursion {k : ℕ} (hk : 1 ≤ k) (D : ℕ → ℝ)
    (hD : ∀ u v, 1 ≤ u → u ≤ v → v ≤ k → D v ≤ D u) :
    let F : ℝ → ℝ := fun θ => ∑ u ∈ Icc 1 k, min θ (D u)
    let Φ : ℕ → ℝ := fun r => 1 - (F (D 1) - F (D r))
    Φ 1 = 1 ∧
    -- Eq. (39)
    (∀ r, 1 ≤ r → r < k → Φ (r + 1) = Φ r - r * (D r - D (r + 1))) ∧
    -- Eq. (40): the stopping index gives the threshold
    (∀ r, 1 ≤ r → r ≤ k → 0 < Φ r → (r = k ∨ Φ (r + 1) ≤ 0) →
      F (D r - Φ r / r) = ∑ u ∈ Icc 1 k, D u - 1 ∧ D r - Φ r / r < D r ∧
        (r < k → D (r + 1) ≤ D r - Φ r / r)) ∧
    -- the search terminates
    (∃ r, 1 ≤ r ∧ r ≤ k ∧ 0 < Φ r ∧ (r = k ∨ Φ (r + 1) ≤ 0)) := by sorry

end FoundationsML.MultiClass
