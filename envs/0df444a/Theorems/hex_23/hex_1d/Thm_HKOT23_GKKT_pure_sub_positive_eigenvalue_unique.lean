-- Prove2me | Theorems.hex_23.hex_1d.Thm_HKOT23_GKKT_pure_sub_positive_eigenvalue_unique
-- name    : HKOT23.GKKT.pure_sub_positive_eigenvalue_unique
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:35:41.99616+00:00
-- url     : https://prove2.me/theorems/231db90e-8a7f-5951-a81b-4abf4eb2c711
-- title:
--   A rank-one positive matrix minus a positive matrix has at most one positive eigenvalue
-- statement:
--   Let $u\in\mathbb C^d$ be arbitrary and let $\sigma\in M_d(\mathbb C)$ be positive semidefinite. For the Hermitian matrix $D=uu^*-\sigma$, let $\lambda_i(D)$ denote its eigenvalues with spectral indices. Then
--   $$\lambda_i(D)>0\ \text{and}\ \lambda_j(D)>0\quad\Longrightarrow\quad i=j.$$
--   Thus there is at most one strictly positive eigenvalue, counted with multiplicity; normalization of $u$ is unnecessary.
--
--   This is the spectral rank-one fact used to compare trace error with operator error.
-- source:
--   Local proved source: [Solutions/HKOT23PureStateTraceBound.lean, lines 11–38](/home/krivi/internship/lean/Solutions/HKOT23PureStateTraceBound.lean:11) (source module Solutions.HKOT23PureStateTraceBound). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_60.hex_f4.Thm_HKOT23_GKKT_no_two_positive_eigenvectors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.pure_sub_positive_eigenvalue_unique {d : ℕ}
    (u : EuclideanSpace ℂ (Fin d)) (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosSemidef)
    (hD : (Matrix.vecMulVec u.ofLp (star u.ofLp)-σ).IsHermitian) :
    ∀ i j : Fin d, 0 < hD.eigenvalues i → 0 < hD.eigenvalues j → i=j := by sorry
