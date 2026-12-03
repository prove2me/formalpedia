-- Prove2me | Theorems.hex_44.hex_5a.Thm_HKOT23_GKKT_pls_pure_reconstruction_exists
-- name    : HKOT23.GKKT.pls_pure_reconstruction_exists
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:10:31.078568+00:00
-- url     : https://prove2.me/theorems/445a2511-bf52-5e07-a751-4b3d8ea6ad77
-- title:
--   Existence of a projected least-squares pure-state reconstruction
-- statement:
--   Let $d\ge1$ and let $L\in\mathbb C^{d\times d}$ be Hermitian with trace one and eigenvalues $\lambda_i$. There exist $x\ge0$ satisfying $\sum_i\max(0,\lambda_i-x)=1$ and a unit vector $v$ that is an eigenvector in the chosen orthonormal eigenbasis of $\sigma=(L-xI)_+$ with a positive eigenvalue. The same chosen $v$ satisfies, for every unit vector $u\in\mathbb C^d$ and every $\eta\in\mathbb R$,
--   $$\|L-uu^*\|_{\rm op}\le\eta\quad\Longrightarrow\quad1-72\eta^2\le|\langle u,v\rangle|.$$
--
--   This is an exact analytic existence theorem for a pure-state reconstruction determined by the observed estimate.
-- source:
--   Local Lean source: `Solutions/HKOT23PLSPureReconstruction.lean`, lines 11–43 (module `Solutions.HKOT23PLSPureReconstruction`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Definitions.hex_a4.hex_09.Def_HKOT23Verified_Def_HKOT23_ProjectedLS
import Definitions.hex_e2.hex_d0.Def_HKOT23Verified_HKOT23ProjectedLS
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_9a.hex_29.Thm_HKOT23_GKKT_density_leading_eigenvalue_exists
import Theorems.hex_88.hex_7b.Thm_HKOT23_GKKT_normalized_leading_projector_trace_error
import Theorems.hex_34.hex_a7.Thm_HKOT23_GKKT_overlap_of_pure_trace_error
import Theorems.hex_7b.hex_54.Thm_HKOT23_GKKT_pls_threshold_exists
import Theorems.hex_0d.hex_0b.Thm_HKOT23_GKKT_projectedLS_threshold_bound
import Theorems.hex_23.hex_1d.Thm_HKOT23_GKKT_pure_sub_positive_eigenvalue_unique
import Theorems.hex_89.hex_34.Thm_HKOT23_GKKT_traceNorm_le_two_operatorNorm_of_positive_unique
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.pls_pure_reconstruction_exists {d : ℕ} (hd : 0 < d)
    (L : Matrix (Fin d) (Fin d) ℂ) (hL : L.IsHermitian) (htrace : L.trace=1) :
    ∃ x : ℝ, 0 ≤ x ∧ (∑ i, max 0 (hL.eigenvalues i-x)=1) ∧
      ∃ v : EuclideanSpace ℂ (Fin d), ‖v‖=1 ∧
        (∃ i : Fin d,
          v=(HKOT23.GKKT.projectedLS_posSemidef L hL x).isHermitian.eigenvectorBasis i ∧
          0 < (HKOT23.GKKT.projectedLS_posSemidef L hL x).isHermitian.eigenvalues i) ∧
        ∀ u : EuclideanSpace ℂ (Fin d), ‖u‖=1 → ∀ eta : ℝ,
          ‖L-Matrix.vecMulVec u.ofLp (star u.ofLp)‖ ≤ eta →
          1-72*eta^2 ≤ ‖inner ℂ u v‖ := by sorry
