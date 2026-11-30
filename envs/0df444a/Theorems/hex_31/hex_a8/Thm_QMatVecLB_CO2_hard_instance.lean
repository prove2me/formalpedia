-- Prove2me | Theorems.hex_31.hex_a8.Thm_QMatVecLB_CO2_hard_instance
-- name    : QMatVecLB.CO2.hard_instance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:39.779878+00:00
-- url     : https://prove2.me/theorems/31a8b77d-ff34-4056-a375-33542df69d59
-- title:
--   Hard quadratic instances are in the function class
-- statement:
--   Let $n\ge1$ and let $A$ be an $n\times n$ real matrix with $\|A\|_F^2\le 2n^2$ and $\|y\|^2\le n^{12}\|A^{\mathsf T}y\|^2$ for all $y\in\mathbb R^n$. Put $\alpha=1/(4n^2)$, $\beta=1/(8n^{14})$ and
--   $$f_A(x)=\frac{\alpha}{2}\|A^{\mathsf T}x\|^2+\beta x_0 .$$
--   Then:
--
--   1. $f_A$ belongs to the class of Corollary 6.9: it is quadratic, $1$-Lipschitz on the unit ball, $\frac{1}{10n^{14}}$-strongly convex, and bounded by $1$ in absolute value on the unit ball.
--   2. Every point $x$ that is $\frac{1}{720n^{49}}$-optimal on the unit ball (in the sense of `optimizerSuccess`) satisfies
--   $$\big|-2n^{12}x_0-V(A)\big|\le n^{-5},\qquad V(A)=\big((AA^{\mathsf T})^{-1}\big)_{00}.$$
--
--   Thus an optimizer reveals the statistic $V(A)$ to high precision.
-- source:
--   Childs, Quantum lower bounds for convex optimization and real matrix-vector query problems (STOC 2027 submission 252), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/252.pdf, Corollary 6.9 (reduction from matrix inversion to convex optimization)

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core

open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
set_option autoImplicit false

namespace QMatVecLB.CO2

theorem hard_instance (n : ℕ) [NeZero n] (A : RMat n) (hA : A ∈ goodSet n) :
    FunctionClass n (hardF (hardAlpha n) (hardBeta n) A) ∧
    ∀ x : RVec n, optimizerSuccess (hardF (hardAlpha n) (hardBeta n) A) x →
      |-(2 * (n : ℝ) ^ 12) * x 0 - invCorner A| ≤ 1 / (n : ℝ) ^ 5 := by sorry

end QMatVecLB.CO2
