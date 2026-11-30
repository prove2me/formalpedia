-- Prove2me | Theorems.hex_0e.hex_22.Thm_APSCounting893_Main_initial_homogeneous_polynomial_identities
-- name    : APSCounting893.Main.initial_homogeneous_polynomial_identities
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:25:42.153349+00:00
-- url     : https://prove2.me/theorems/0e22c6bb-eb3e-5dae-aba8-c7d4e41fd5a9
-- title:
--   Homogeneity and coordinate restrictions of the explicit initial system
-- statement:
--   For a finite set $A\subset\mathbb Q$, define the source's homogeneous initial polynomial in $n+1$ coordinates by
--   $$G_{A,n}(X_0,\ldots,X_n)=\prod_{k\in A}\sum_{j=0}^n k^jX_j.$$
--   Then:
--   1. $G_{A,n}$ is homogeneous of degree $|A|$.
--   2. Specializing its last coordinate to $1$ gives the actual affine initial-system equation:
--   $$G_{A,n}(x,1)=\prod_{k\in A}\left(k^n+\sum_{j<n}k^jx_j\right).$$
--   3. Specializing the last coordinate of the next system to zero gives
--   $$G_{A,n+1}(X_0,\ldots,X_n,0)=G_{A,n}(X_0,\ldots,X_n).$$
--
--   These identities connect the explicit affine initial roots with the compatible homogeneous systems in the resultant recursion, including the zero-dimensional and empty-product cases.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.1, printed p. 33 (PDF p. 35), and the compatible-system construction in Definition 5.5 and Lemma 5.6, printed p. 35 (PDF p. 37), https://arxiv.org/pdf/2602.17904. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fin.VecNotation
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.initial_homogeneous_polynomial_identities (n : ℕ) (A : Finset ℚ) :
    (∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j :
      MvPolynomial (Fin (n+1)) ℚ).IsHomogeneous A.card ∧
    MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>MvPolynomial.X j))
      (∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j)=
        initialAffineSystemEquation A ∧
    MvPolynomial.killCompl (Fin.castSucc_injective (n+1))
      (∏ k∈A,∑ j : Fin (n+1+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j)=
        (∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j) := by sorry
