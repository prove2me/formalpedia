-- Prove2me | Theorems.hex_34.hex_a7.Thm_HKOT23_GKKT_overlap_of_pure_trace_error
-- name    : HKOT23.GKKT.overlap_of_pure_trace_error
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:04.565387+00:00
-- url     : https://prove2.me/theorems/34a7cfa1-a395-570a-90fe-6990d833f4a5
-- title:
--   Pure-state overlap from a trace norm error bound
-- statement:
--   Let $d\in\mathbb N$, let $u,v\in\mathbb C^d$ have norm one, and let $\delta\in\mathbb R$. If
--   $$\|vv^*-uu^*\|_1\le\delta,$$
--   then
--   $$1-\frac{\delta^2}{2}\le|\langle u,v\rangle|.$$
--
--   Here $\|\cdot\|_1$ is the project trace norm. This converts the reconstruction's pure density-matrix error into its vector overlap guarantee.
-- source:
--   Local Lean source: `Solutions/HKOT23PureTraceOverlap.lean`, lines 9–41 (module `Solutions.HKOT23PureTraceOverlap`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.overlap_of_pure_trace_error {d : ℕ}
    (u v : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (delta : ℝ) (hclose : WildeQIT.traceNorm
      (Matrix.vecMulVec v.ofLp (star v.ofLp)-Matrix.vecMulVec u.ofLp (star u.ofLp)) ≤ delta) :
    1-delta^2/2 ≤ ‖inner ℂ u v‖ := by sorry
