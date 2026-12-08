-- Prove2me | Theorems.hex_32.hex_24.Thm_TCS500_Atlas_TCS7438
-- name    : TCS500.Atlas.TCS7438
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:16.2345+00:00
-- url     : https://prove2.me/theorems/3224eb3b-a6aa-577e-9ff0-104937fb2838
-- title:
--   Polynomial-time integer programming with bounded subdeterminants (TCS-7438)
-- statement:
--   For every fixed integer $\Delta\ge1$, is there a deterministic polynomial-time algorithm for integer linear optimization $\min\{c^{\mathsf T}x:Ax\le b,\ x\in\mathbb Z^n\}$, on inputs for which every square submatrix of A has determinant of absolute value at most $\Delta$?
--
--   The matrix A is integral with m rows and n columns, and b and c are integral vectors of lengths m and n. All entries, signs and dimensions are explicitly encoded in binary; $N$ is the total input bit length. Every square submatrix of each size 1 through min(m,n) is covered by the determinant promise, including singular submatrices. There is no restriction on the number of nonzero entries per row or column, and n is not fixed.
--
--   For each fixed $\Delta$, the algorithm must run in at most $C_\Delta(N+1)^{k_\Delta}$ bit operations for constants depending only on $\Delta$. Thus this is a polynomial-time question for each fixed parameter value, not a strongly polynomial or fixed-parameter-tractable running-time requirement. Correctness is only required on promised matrices; recognizing the promise is not part of the task. The output is INFEASIBLE if no integral feasible point exists, UNBOUNDED if feasible objective values have no lower bound, and otherwise an integral feasible minimizer and its exact objective value. The vectors and values use binary encodings.
--
--   Give a complete Lean-checked algorithmic existence proof for every fixed Delta with the stated bit-time bounds and all three outcomes, or refute it. An algorithm with an additional row-sparsity restriction or fixed dimension does not settle the question; an obstruction that invokes an additional complexity hypothesis settles the negative answer only if that hypothesis is proved.
-- source:
--   TCS-7438, Polynomial-time integer programming with bounded subdeterminants, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7438. Samuel Fiorini; Gwenaël Joret; Stefan Weltge; Yelena Yuditsky Integer programs with bounded subdeterminants and two nonzeros per row, Abstract; JACM 72(1), Article 3. https://arxiv.org/abs/2106.05947v4. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Optimization.lean (Atlas500.B.tcs7438).

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

theorem TCS500.Atlas.TCS7438 :
    Atlas500.B.tcs7438 := by sorry
