-- Prove2me | Theorems.hex_42.hex_80.Thm_FoundationsML_MultiClass_crammer_singer_reduced_qp_solution
-- name    : FoundationsML.MultiClass.crammer_singer_reduced_qp_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:44:58.328863+00:00
-- url     : https://prove2.me/theorems/4280c392-41ff-5a2f-b6d1-ff686c6578c2
-- title:
--   Closed-form solution $\nu_r^*=\min\{\theta^*,D_r\}$ of the reduced multiclass-SVM quadratic program (Crammer–Singer, Thm 1)
-- statement:
--   This is Theorem 1 of Crammer and Singer, *On the algorithmic implementation of multiclass kernel-based vector machines* (JMLR 2001, Section 6, p. 277). It solves in closed form the small quadratic program that their decomposition method for the multiclass SVM of Chapter 9 solves for one example at a time.
--
--   **The reduced problem.** Given $D\in\mathbb R^k$ with $k\ge1$, consider
--   $$
--   \min_{\nu\in\mathbb R^k}\ \|\nu\|^2\qquad\text{subject to}\quad\nu_r\le D_r\ (r=1,\dots,k),\qquad\sum_{r=1}^k\nu_r=\sum_{r=1}^kD_r-1 .\qquad(34)
--   $$
--
--   **Statement.**
--
--   1. The equation
--   $$
--   \sum_{r=1}^k\min\{\theta,D_r\}=\sum_{r=1}^kD_r-1\qquad(37)
--   $$
--   has exactly one real solution $\theta^\star$.
--   2. If $\theta^\star$ solves (37) and $\nu^*_r=\min\{\theta^\star,D_r\}$, then every feasible point $\nu\ne\nu^*$ of (34) satisfies
--   $$
--   \|\nu\|^2>\|\nu^*\|^2 .
--   $$
--
--   The vector $\nu^*$ is feasible by construction, so it is the unique minimizer of (34). The optimal dual variables of the multiclass SVM for one example are therefore obtained by a one-dimensional search for $\theta^\star$, which the paper's fixed-point algorithm (Theorem 2) performs.
--
--   **Formalization Note.** The paper writes "for every point $\bar\nu$"; as in its proof, this means every feasible point different from $\nu^*$.
-- source:
--   Crammer, Singer, On the algorithmic implementation of multiclass kernel-based vector machines, JMLR 2:265-292, 2001 (https://www.jmlr.org/papers/volume2/crammer01a/crammer01a.pdf), Section 6, Eqs. (34)-(37) and Theorem 1, p. 277

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem crammer_singer_reduced_qp_solution (k : ℕ) (hk : 1 ≤ k) (D : Fin k → ℝ) :
    (∃! θ : ℝ, ∑ r, min θ (D r) = ∑ r, D r - 1) ∧
    ∀ θ : ℝ, ∑ r, min θ (D r) = ∑ r, D r - 1 →
      ∀ ν : Fin k → ℝ, (∀ r, ν r ≤ D r) → ∑ r, ν r = ∑ r, D r - 1 →
        ν ≠ (fun r => min θ (D r)) → ∑ r, (min θ (D r)) ^ 2 < ∑ r, (ν r) ^ 2 := by sorry

end FoundationsML.MultiClass
