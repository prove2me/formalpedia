-- Prove2me | Theorems.hex_2f.hex_ec.Thm_TraceNormCompare_traceNorm_eq_sum_sqrt_eigenvalues
-- name    : TraceNormCompare.traceNorm_eq_sum_sqrt_eigenvalues
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T19:11:22.816723+00:00
-- url     : https://prove2.me/theorems/2fecfd2a-c56c-58d4-8ead-ed0a04ecf6ae
-- title:
--   The trace norm is the sum of the singular values
-- statement:
--   For a square complex matrix $M$, the trace norm is the sum of the square roots of the eigenvalues of
--   $M^{\dagger} M$:
--   $$ \|M\|_1 = \sum_i \sqrt{\lambda_i(M^{\dagger} M)}, $$
--   i.e. the sum of the singular values of $M$. (The hypothesis is that $M^{\dagger}M$ is Hermitian,
--   which fixes the eigenvalue enumeration being summed over.)
-- source:
--   Derived statements, proved here. Basic comparison inequalities between the trace norm and the Frobenius norm of the QAlgorithms definitions, both expressed through the eigenvalues of M-dagger M. Submitted as the elementary bricks a trace-norm argument needs before the triangle inequality (which requires polar decomposition) is available.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances

open QAlgorithms

open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.Frobenius

noncomputable section

namespace TraceNormCompare

theorem traceNorm_eq_sum_sqrt_eigenvalues {iota : Type*} [Fintype iota] [DecidableEq iota]
    (M : Matrix iota iota ℂ) (hA : (Mᴴ * M).IsHermitian) :
    traceNorm M = ∑ i, Real.sqrt (hA.eigenvalues i) := by
  sorry

end TraceNormCompare
