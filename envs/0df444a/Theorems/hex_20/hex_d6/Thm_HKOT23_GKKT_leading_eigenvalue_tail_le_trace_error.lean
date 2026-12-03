-- Prove2me | Theorems.hex_20.hex_d6.Thm_HKOT23_GKKT_leading_eigenvalue_tail_le_trace_error
-- name    : HKOT23.GKKT.leading_eigenvalue_tail_le_trace_error
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:06:44.521169+00:00
-- url     : https://prove2.me/theorems/20d6fd47-fbba-5928-b09f-8e2f7813538c
-- title:
--   Trace-norm approximation bounds the leading eigenvalue deficit
-- statement:
--   Let $\sigma\in M_d(\mathbb C)$ be positive semidefinite, and choose a spectral index $i$ with eigenvalue $\lambda_i=\|\sigma\|_{\mathrm{op}}$. Let $u\in\mathbb C^d$ have norm one and let $\delta\in\mathbb R$ satisfy $\|\sigma-uu^*\|_1\le\delta$, where $\|\cdot\|_1$ is the trace norm. Then
--   $$1-\lambda_i\le\delta.$$
--   No trace-one hypothesis on $\sigma$ is required.
--
--   This controls the loss in replacing an approximate positive matrix by its leading spectral component.
-- source:
--   Local proved source: [Solutions/HKOT23LeadingEigenvalue.lean, lines 39–65](/home/krivi/internship/lean/Solutions/HKOT23LeadingEigenvalue.lean:39) (source module Solutions.HKOT23LeadingEigenvalue). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_82.hex_89.Thm_HKOT23_LocalTraceNorm_trace_pairing_contraction
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.leading_eigenvalue_tail_le_trace_error {d : ℕ}
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosSemidef) (i : Fin d)
    (hnorm : ‖σ‖=hσ.isHermitian.eigenvalues i)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (delta : ℝ)
    (hclose : WildeQIT.traceNorm (σ-Matrix.vecMulVec u.ofLp (star u.ofLp)) ≤ delta) :
    1-hσ.isHermitian.eigenvalues i ≤ delta := by sorry
