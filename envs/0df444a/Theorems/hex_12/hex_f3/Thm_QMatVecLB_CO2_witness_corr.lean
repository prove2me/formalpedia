-- Prove2me | Theorems.hex_12.hex_f3.Thm_QMatVecLB_CO2_witness_corr
-- name    : QMatVecLB.CO2.witness_corr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:44.266827+00:00
-- url     : https://prove2.me/theorems/12f31717-0b8e-46ad-aa60-dd391667b477
-- title:
--   Correlation of the witness with the decision statistic
-- statement:
--   Let $n\ge1$, let $A$ be an $n\times n$ matrix with independent $N(0,1)$ entries, let $q$ be the dual witness $q(A)=\int_0^\infty\det(A^{\mathsf T}A-tI)e^{-t}\,dt$, let $V(A)=((AA^{\mathsf T})^{-1})_{00}$, and let $\Psi(V)=e^{-1/(2V)}$ for $V>0$ and $\Psi(V)=0$ otherwise. Then $q\cdot\Psi\circ V$ is integrable and
--   $$\mathbb E\big[q(A)\,\Psi(V(A))\big]=-\frac{(n-1)!}{2\sqrt2}.$$
--
--   Conditionally on the rows other than row $0$, $V(A)=1/s^2$ where $s$ is a standard Gaussian, and $q$ is a centered quadratic form in row $0$ whose coefficient along the normal direction has mean $(n-1)!$. This is the analogue of Lemma 6.4 of the source for the decision function $\Psi$.
-- source:
--   Childs, Quantum lower bounds for convex optimization and real matrix-vector query problems (STOC 2027 submission 252), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/252.pdf, Lemma 6.4 (E[q(B) P(B)] = (n-1)! E[g(u^T B^{-1} v)])

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core

open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
set_option autoImplicit false

namespace QMatVecLB.CO2

theorem witness_corr (n : ℕ) [NeZero n] :
    Integrable (fun A : RMat n => witness A * decPsi (invCorner A)) (gaussMat n) ∧
    ∫ A, witness A * decPsi (invCorner A) ∂gaussMat n =
      -((n - 1).factorial : ℝ) / (2 * Real.sqrt 2) := by sorry

end QMatVecLB.CO2
