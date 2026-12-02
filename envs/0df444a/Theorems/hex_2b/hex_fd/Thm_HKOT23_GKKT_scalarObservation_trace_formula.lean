-- Prove2me | Theorems.hex_2b.hex_fd.Thm_HKOT23_GKKT_scalarObservation_trace_formula
-- name    : HKOT23.GKKT.scalarObservation_trace_formula
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:36:17.297944+00:00
-- url     : https://prove2.me/theorems/2bfd2b92-785c-597c-ba54-16f3d809f0d8
-- title:
--   The centered scalar observation is a trace pairing
-- statement:
--   Let $u,z,v\in\mathbb C^d$, with $\|v\|=1$, and put
--   $$B_{u,z}=zz^*-\frac{1+|\langle u,z\rangle|^2}{d+1}I,\qquad Y_{u,z}(v)=(d+1)|\langle z,v\rangle|^2-1-|\langle u,z\rangle|^2.$$
--   Then
--   $$Y_{u,z}(v)=(d+1)\operatorname{Re}\operatorname{tr}(vv^*B_{u,z}).$$
--   The formal names are $\operatorname{scalarCenter}$ and $\operatorname{scalarObservation}$.
--
--   This is the scalar reformulation used at the start of the uniform-POVM Bernstein moment argument.
-- source:
--   Local proved source: [Solutions/HKOT23GKKTScalarCenter.lean, lines 58–73](/home/krivi/internship/lean/Solutions/HKOT23GKKTScalarCenter.lean:58) (source module Solutions.HKOT23GKKTScalarCenter). GKKT20 Section X.D, the scalar reformulation at the start of the proof of Lemma 4, with centered matrix (34); Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_ae.hex_d4.Def_HKOT23Verified_Def_HKOT23_GKKTScalar
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.scalarObservation_trace_formula {d : ℕ} (u z v : EuclideanSpace ℂ (Fin d))
    (hv : ‖v‖=1) :
    HKOT23.GKKT.scalarObservation u z v=((d:ℝ)+1)*
      (Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)*HKOT23.GKKT.scalarCenter u z)).re := by sorry
