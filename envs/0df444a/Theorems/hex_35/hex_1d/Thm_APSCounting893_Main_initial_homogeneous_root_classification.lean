-- Prove2me | Theorems.hex_35.hex_1d.Thm_APSCounting893_Main_initial_homogeneous_root_classification
-- name    : APSCounting893.Main.initial_homogeneous_root_classification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:48:50.274604+00:00
-- url     : https://prove2.me/theorems/351d6f39-90b7-5c97-965b-91c6b82d4fb6
-- title:
--   All initial homogeneous roots are affine selected roots up to scale
-- statement:
--   Let $K$ be a field extension of $\mathbb Q$, and let $A_0,\ldots,A_{n-1}\subset\mathbb Q$ be pairwise disjoint finite sets. Define
--   $$L_k(Z)=\sum_{j=0}^n k^jZ_j,\qquad G_i(Z)=\prod_{k\in A_i}L_k(Z).$$
--   For every nonzero vector $z\in K^{n+1}$,
--   $$G_i(z)=0\ \text{for all }i
--   \quad\Longleftrightarrow\quad
--   z=c\,(x(r),1)$$
--   for some selections $r_i\in A_i$ and a scalar $c\in K^\times$, where $x(r)$ is the vector of lower coefficients of the monic polynomial $\prod_i(T-r_i)$, mapped to $K$.
--
--   Thus no projective common root lies on the hyperplane $Z_n=0$, and all roots over any characteristic-zero coefficient extension are obtained from the selected rational roots. This is the projective initial-root description needed for the homotopy and Poisson product construction.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definition 5.1 and Lemmas 5.2–5.3, printed p. 33 / PDF p. 35; Definition 5.8 and Lemma 5.10, printed pp. 36–38 / PDF pp. 38–40, https://arxiv.org/pdf/2602.17904. Supporting initial-system identity for Corollary 5.13, invoked in Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.initial_homogeneous_root_classification {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (A : Fin n → Finset ℚ) (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (z : Fin (n+1) → K) (hz : z≠0) :
    (∀ i : Fin n,∏ k ∈ A i,
      (∑ j : Fin (n+1),(algebraMap ℚ K k)^j.val*z j)=0) ↔
      ∃ (r : Fin n → ℚ) (c : K),(∀ i,r i ∈ A i) ∧ c≠0 ∧
        z=Fin.lastCases c (fun j : Fin n=>c*algebraMap ℚ K (initialRootCoordinates r j)) := by sorry
