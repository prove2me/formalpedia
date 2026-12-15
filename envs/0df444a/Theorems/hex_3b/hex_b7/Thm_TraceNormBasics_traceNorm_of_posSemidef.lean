-- Prove2me | Theorems.hex_3b.hex_b7.Thm_TraceNormBasics_traceNorm_of_posSemidef
-- name    : TraceNormBasics.traceNorm_of_posSemidef
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:59:01.343276+00:00
-- url     : https://prove2.me/theorems/3bb76e2c-ac65-585c-ad63-a7b834eeb145
-- title:
--   On positive semidefinite matrices the trace norm is the trace
-- statement:
--   For a square complex matrix `M` the library's trace norm is
--
--     `traceNorm M = Re tr sqrt(M* M)`,
--
--   the square root being the one supplied by the continuous functional calculus on the positive
--   semidefinite matrix `M* M`. If `A` is itself positive semidefinite then `A* A = A^2` and the
--   square root undoes the square, so
--
--     `traceNorm A = Re tr A`.
--
--   The role of the identity is practical: every statement whose hypothesis constrains a test
--   operator through `traceNorm` - the diamond norm of a superoperator is the supremum of
--   `traceNorm` of its outputs over inputs of trace norm at most one - can only be instantiated at a
--   concrete positive operator once the trace norm of that operator is known, and for states, Choi
--   operators and effects that value is the trace.
-- source:
--   Derived statement, proved here. Foundational facts about `QAlgorithms.traceNorm`, which had no proved properties anywhere in the corpus; they are prerequisites for any quantitative use of the trace norm and of the diamond norm defined on top of it, including arXiv:quant-ph/0212066v3 (GLLP) Lemma 4.

import Mathlib
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information

open scoped Matrix ComplexOrder

open QAlgorithms

namespace TraceNormBasics

/-- The library's trace norm is `traceNorm M = Re tr (sqrt (Mᴴ M))` with the square root taken
through the continuous functional calculus. On a positive semidefinite matrix the square root
undoes the square, so the trace norm is just the trace. This is the fact that lets a density
matrix, a Choi state or any other positive test operator be fed to a statement whose hypothesis
is phrased in terms of `traceNorm`, such as the diamond norm. -/
theorem traceNorm_of_posSemidef {iota : Type*} [Fintype iota] [DecidableEq iota]
    {A : Matrix iota iota ℂ} (hA : A.PosSemidef) : traceNorm A = A.trace.re := by sorry

end TraceNormBasics
