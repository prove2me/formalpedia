-- Prove2me | Theorems.hex_2d.hex_74.Thm_HKOT23_LocalTraceNorm_trace_in_eigenbasis
-- name    : HKOT23.LocalTraceNorm.trace_in_eigenbasis
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:44.66041+00:00
-- url     : https://prove2.me/theorems/2d74bfbc-ea2c-5caf-b75c-ddde3b517870
-- title:
--   Trace expansion in an orthonormal eigenbasis of a Hermitian matrix
-- statement:
--   Let $I$ be finite, let $A,H\in\mathbb C^{I\times I}$, and assume $H$ is Hermitian. If $(e_i)_{i\in I}$ is the chosen orthonormal eigenvector basis of $H$, then
--   $$\operatorname{tr}A=\sum_{i\in I}\langle e_i,Ae_i\rangle.$$
--
--   The matrix $A$ is arbitrary. This expresses traces in the eigenbasis used for local trace norm estimates.
-- source:
--   Local Lean source: `Solutions/HKOT23LocalTraceBounds.lean`, lines 10–33 (module `Solutions.HKOT23LocalTraceBounds`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.LocalTraceNorm
end HKOT23.LocalTraceNorm
open HKOT23.LocalTraceNorm

theorem HKOT23.LocalTraceNorm.trace_in_eigenbasis {I : Type} [Fintype I] [DecidableEq I]
    (A H : Matrix I I ℂ) (hH : H.IsHermitian) :
    A.trace=∑ i,inner ℂ (hH.eigenvectorBasis i)
      ((Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)) A (hH.eigenvectorBasis i)) := by sorry
