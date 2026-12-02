-- Prove2me | Theorems.hex_27.hex_40.Thm_HKOT23_LocalTraceNorm_hermitian_traceNorm_attained
-- name    : HKOT23.LocalTraceNorm.hermitian_traceNorm_attained
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:43.868165+00:00
-- url     : https://prove2.me/theorems/27405a2f-59e1-5eca-8971-b7687d954fde
-- title:
--   A contraction attains the trace norm pairing of a Hermitian matrix
-- statement:
--   Let $I$ be finite and let $A\in\mathbb C^{I\times I}$ be Hermitian. There is a complex matrix $S$ on the same index set with
--   $$\|S\|_{\rm op}\le1,\qquad |\operatorname{tr}(AS)|=\|A\|_1.$$
--
--   This provides an attained dual pairing for the project trace norm on Hermitian matrices.
-- source:
--   Local Lean source: `Solutions/HKOT23LocalHermitianTraceNorm.lean`, lines 22–64 (module `Solutions.HKOT23LocalHermitianTraceNorm`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.LocalTraceNorm
end HKOT23.LocalTraceNorm
open HKOT23.LocalTraceNorm

theorem HKOT23.LocalTraceNorm.hermitian_traceNorm_attained {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    ∃ S : Matrix I I ℂ,‖S‖ ≤ 1 ∧ ‖(A*S).trace‖=WildeQIT.traceNorm A := by sorry
