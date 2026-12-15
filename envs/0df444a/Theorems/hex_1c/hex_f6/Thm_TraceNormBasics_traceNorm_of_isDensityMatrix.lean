-- Prove2me | Theorems.hex_1c.hex_f6.Thm_TraceNormBasics_traceNorm_of_isDensityMatrix
-- name    : TraceNormBasics.traceNorm_of_isDensityMatrix
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:59:01.135222+00:00
-- url     : https://prove2.me/theorems/1cf64e86-739f-52e5-95ed-451cda29f695
-- title:
--   A density matrix has trace norm one
-- statement:
--   A density matrix `rho` is positive semidefinite with `tr rho = 1`. Its trace norm is then
--
--     `traceNorm rho = 1`.
--
--   This is the normalization statement that makes a quantum state an admissible test input wherever
--   the side condition `traceNorm X <= 1` appears, as it does in the definition of the diamond norm.
-- source:
--   Derived statement, proved here. Foundational facts about `QAlgorithms.traceNorm`, which had no proved properties anywhere in the corpus; they are prerequisites for any quantitative use of the trace norm and of the diamond norm defined on top of it, including arXiv:quant-ph/0212066v3 (GLLP) Lemma 4.

import Mathlib
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information

open scoped Matrix ComplexOrder

open QAlgorithms

namespace TraceNormBasics

/-- A density matrix is positive semidefinite with unit trace, so its trace norm is one. This is
the normalization needed to use a quantum state as an admissible test input wherever the
condition `traceNorm X ≤ 1` appears. -/
theorem traceNorm_of_isDensityMatrix {iota : Type*} [Fintype iota] [DecidableEq iota]
    {rho : Matrix iota iota ℂ} (hrho : IsDensityMatrix rho) : traceNorm rho = 1 := by sorry

end TraceNormBasics
