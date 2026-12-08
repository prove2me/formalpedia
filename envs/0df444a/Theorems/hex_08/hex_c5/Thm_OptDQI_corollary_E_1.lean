-- Prove2me | Theorems.hex_08.hex_c5.Thm_OptDQI_corollary_E_1
-- name    : OptDQI.corollary_E_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:56.871669+00:00
-- url     : https://prove2.me/theorems/08c5da99-4c15-5c91-bfb7-11b2093013df
-- title:
--   Corollary E.1 — exact counts for $A=\mathbb F_2^{2k}$
-- statement:
--   Let $k$ be a positive integer and $A=\mathbb F_2^{2k}$, the $2k$-dimensional affine subspace of $\mathbb F_2^{2k}$. Then
--
--   $$
--   |A\cap R_k|=2^{2k-1}+2^{k-1},\qquad |A\cap S_k|=2^{2k-1}-2^{k-1}.
--   $$
--
--   This is the case $d=2k$ of Theorem IV.4.
--
--   Differences from the source:
--   - encoding: $\mathbb F_2^{2k}$ with coordinates $x_1,\dots,x_{2k}$ and $S_k$ via $\sum_i x_ix_{i+k}$ → pairs $(x,y)\in\mathbb F_2^k\times\mathbb F_2^k$ with $y_i=x_{i+k}$, $R_k,S_k$ as in (10)-(11); reason: the paper's own equivalent form (10)-(11) of the same sets; same instances
--   - encoding: $A=\mathbb F_2^{2k}$ → the top affine subspace `⊤`; reason: `⊤` has carrier the whole space; same set
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 51, Corollary E.1, eqs. (E6)-(E7)

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

namespace OptDQI

/-- Corollary E.1 (arXiv:2510.10967v2, p. 51). For every positive integer $k$ and
$A = \mathbb F_2^{2k}$ (the whole space, as an affine subspace):
$|A \cap R_k| = 2^{2k-1} + 2^{k-1}$ and $|A \cap S_k| = 2^{2k-1} - 2^{k-1}$. -/
theorem corollary_E_1 (k : ℕ) (hk : 1 ≤ k) :
    ((((⊤ : AffineSubspace (ZMod 2) (V k)) : Set (V k)) ∩ Rset k).ncard : ℤ) =
        2 ^ (2 * k - 1) + 2 ^ (k - 1) ∧
      ((((⊤ : AffineSubspace (ZMod 2) (V k)) : Set (V k)) ∩ Sset k).ncard : ℤ) =
        2 ^ (2 * k - 1) - 2 ^ (k - 1) := by sorry

end OptDQI
