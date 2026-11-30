-- Prove2me | Theorems.hex_44.hex_a2.Thm_APSCounting893_Main_initial_system_jacobian_nonsingular
-- name    : APSCounting893.Main.initial_system_jacobian_nonsingular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:38:16.559057+00:00
-- url     : https://prove2.me/theorems/44a21737-7107-5f8f-a226-c4cc5db7f592
-- title:
--   Vandermonde factorization and invertibility of the initial-system Jacobian
-- statement:
--   Let $A_0,\ldots,A_{n-1}$ be pairwise disjoint finite rational blocks and let $r_i\in A_i$. Write $\xi(r)$ for the selected-root coordinates of the initial system, and set
--   $$\kappa_i=\prod_{k\in A_i\setminus\{r_i\}}\ell_k(\xi(r)).$$
--   Let $J$ be the actual polynomial Jacobian of $g_i=\prod_{k\in A_i}\ell_k$ evaluated at $\xi(r)$. Then
--   $$J=\operatorname{diag}(\kappa_i)\operatorname{Vand}(r),\qquad \det J\ne0.$$
--   Consequently the ordinary rational matrix inverse satisfies
--   $$J^{-1}J=JJ^{-1}=I.$$
--   The diagonal entries are the products of all unselected factors. This retains the source's full Jacobian factorization and justifies scaling the homotopy equations by the inverse Jacobian.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Lemma 5.3, printed p. 33 / PDF p. 35, https://arxiv.org/pdf/2602.17904. The finite rational blocks structurally generalize the disjoint consecutive integer blocks in Definition 5.1; the proof uses only this disjointness. This Jacobian is used by Definition 5.8 and Corollary 5.13, invoked by Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.initial_system_jacobian_nonsingular {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j)) (r : Fin n → ℚ) (hr : ∀ i,r i ∈ A i) :
    let kappa : Fin n → ℚ:=fun i=>∏ k ∈ (A i).erase (r i),
      MvPolynomial.eval (initialRootCoordinates r) (initialAffineLinearForm k)
    let J : Matrix (Fin n) (Fin n) ℚ:=fun i j=>MvPolynomial.eval (initialRootCoordinates r)
      (MvPolynomial.pderiv j (initialAffineSystemEquation (A i)))
    J=Matrix.diagonal kappa*Matrix.vandermonde r ∧ J.det≠0 ∧ J⁻¹*J=1 ∧ J*J⁻¹=1 := by sorry
