-- Prove2me | Theorems.hex_06.hex_b7.Thm_TCS500_Atlas_TCS7007
-- name    : TCS500.Atlas.TCS7007
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:29.453457+00:00
-- url     : https://prove2.me/theorems/06b760b9-7ae7-5dde-b682-fcb08d62359b
-- title:
--   Input-sparsity relative spectral low-rank approximation (TCS-7007)
-- statement:
--   Is there a randomized algorithm and absolute constants $C,b>0$ that, for every real $n\times n$ matrix $A$, integer $1\leq k<n$ and rational $0<\varepsilon\leq1/2$, returns $Z\in\mathbb R^{n\times k}$ with orthonormal columns such that
--
--   $$
--   \|A-ZZ^{\mathsf T}A\|_2\leq(1+\varepsilon)\min_{\operatorname{rank}(B)\leq k}\|A-B\|_2
--   $$
--
--    with probability at least $2/3$, using at most $C\operatorname{nnz}(A)+Cn(k/\varepsilon)^b$ operations?
--
--   The matrix is given as a list of its nonzero entries, each with its row index, column index and real value; unspecified entries are zero and index pairs do not repeat. The integer $\operatorname{nnz}(A)$ is the length of this list. The spectral norm is $\|D\|_2=\sup_{\|x\|_2=1}\|Dx\|_2$. For singular values $\sigma_1(A)\geq\cdots\geq\sigma_n(A)\geq0$, the optimum on the right is $\sigma_{k+1}(A)$. Orthonormality means $Z^{\mathsf T}Z=I_k$, so $ZZ^{\mathsf T}$ is an orthogonal projection of rank $k$. The output is the explicit matrix $Z$; forming the generally dense product $ZZ^{\mathsf T}A$ is not required. All real input matrices are included, with no gap, conditioning, spectral-decay, positivity or distributional promise. If $\operatorname{rank}(A)\leq k$, the required residual is exactly zero on a successful run. The selected arithmetic model is a uniform real RAM with unit-cost addition, subtraction, multiplication, division by nonzero values, square root of a nonnegative value, real comparison, and indexed memory access. Registers store exact reals or integer indices; integer indexing arithmetic is charged, and no real-to-integer floor or bit extraction is a free primitive. Independent fair random bits and independent standard normal real samples are available at unit cost. This explicitly adopts the ideal arithmetic and sampling convention used in randomized numerical linear algebra; bit complexity is not the target. The operation bound includes reading the input, all preprocessing, random sampling and writing the output, and must hold on every random run. Only correctness may fail with probability at most one third, separately for each fixed input. A single algorithm and the same constants work for all parameters; $n\geq2$.
--
--   The uniform program may name finitely many rational scalar constants and integer constants. It can form other scalars using the listed arithmetic instructions. Integer registers support ordinary arithmetic and comparisons for indexing, including integer quotient and remainder. Reading an input cell and writing an output entry are separate operations.
--
--   Give a complete Lean-checked algorithm and proofs of its probability guarantee and stated arithmetic running time, or prove that no such algorithm exists in this model. The coefficient of the nonzero-entry term must be an absolute constant: multiplying that term by k, inverse accuracy or logarithms of n misses the target. Frobenius-norm error, additive spectral error, extra output rank, or a bound conditional on a singular-value gap does not establish the displayed claim.
-- source:
--   TCS-7007, Input-sparsity relative spectral low-rank approximation, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7007. David P. Woodruff Sketching as a Tool for Numerical Linear Algebra, Open Question 1 and Equation (65), PDF page 127; Theorems 47 and 60. https://arxiv.org/abs/1411.4357. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ExtendedArithmetic.lean (Atlas500.B.Extended.spectralApproximation).

import Definitions.hex_d0.hex_5e.Def_TCS500_B_Arithmetic

theorem TCS500.Atlas.TCS7007 :
    Atlas500.B.Extended.spectralApproximation := by sorry
