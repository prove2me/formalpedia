-- Prove2me | Theorems.hex_31.hex_3b.Thm_HKOT23_LocalTraceNorm_hermitian_traceNorm_triangle
-- name    : HKOT23.LocalTraceNorm.hermitian_traceNorm_triangle
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:06:38.806607+00:00
-- url     : https://prove2.me/theorems/313b030d-9f7f-5646-9d1c-fcd37c76bc32
-- title:
--   Triangle inequality for the trace norm of Hermitian matrices
-- statement:
--   Let $I$ be a finite index set and let $A,B\in M_I(\mathbb C)$ be Hermitian. Their trace norms satisfy
--   $$\|A+B\|_1\le\|A\|_1+\|B\|_1.$$
--   Here $\|\cdot\|_1$ denotes the matrix trace norm implemented as $\operatorname{WildeQIT.traceNorm}$.
--
--   This provides the Hermitian trace-norm estimate used in spectral truncation and rank-one reconstruction bounds.
-- source:
--   Local proved source: [Solutions/HKOT23LocalHermitianTraceNorm.lean, lines 66–72](/home/krivi/internship/lean/Solutions/HKOT23LocalHermitianTraceNorm.lean:66) (source module Solutions.HKOT23LocalHermitianTraceNorm). HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_27.hex_40.Thm_HKOT23_LocalTraceNorm_hermitian_traceNorm_attained
import Theorems.hex_82.hex_89.Thm_HKOT23_LocalTraceNorm_trace_pairing_contraction
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.LocalTraceNorm
end HKOT23.LocalTraceNorm
open HKOT23.LocalTraceNorm

theorem HKOT23.LocalTraceNorm.hermitian_traceNorm_triangle {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    WildeQIT.traceNorm (A+B) ≤ WildeQIT.traceNorm A+WildeQIT.traceNorm B := by sorry
