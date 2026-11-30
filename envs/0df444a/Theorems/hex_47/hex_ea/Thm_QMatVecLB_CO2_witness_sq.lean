-- Prove2me | Theorems.hex_47.hex_ea.Thm_QMatVecLB_CO2_witness_sq
-- name    : QMatVecLB.CO2.witness_sq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:40.983129+00:00
-- url     : https://prove2.me/theorems/47ea60d4-e777-4011-9a5d-caf523d8703b
-- title:
--   Second moment of the dual witness
-- statement:
--   Let $A$ be an $n\times n$ matrix with independent $N(0,1)$ entries and let
--   $$q(A)=(-1)^n\sum_{m\ge0} m!\,[X^m]\chi_{A^{\mathsf T}A}(X)=\int_0^\infty\det(A^{\mathsf T}A-tI)\,e^{-t}\,dt$$
--   be the dual witness, where $\chi$ denotes the characteristic polynomial. Then $q$ is measurable, $q^2$ is integrable, and
--   $$\mathbb E\big[q(A)^2\big]\le n!\,(n+1)! .$$
--
--   In fact equality holds; this is the normalization of the witness.
-- source:
--   Childs, Quantum lower bounds for convex optimization and real matrix-vector query problems (STOC 2027 submission 252), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/252.pdf, Lemma 5.4 (E[q(A)^2] = E[q(A) det(A)^2] = (n+1)! n!)

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core

open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
set_option autoImplicit false

namespace QMatVecLB.CO2

theorem witness_sq (n : ℕ) :
    Measurable (fun A : RMat n => witness A) ∧
    Integrable (fun A : RMat n => witness A ^ 2) (gaussMat n) ∧
    ∫ A, witness A ^ 2 ∂gaussMat n ≤ (n.factorial : ℝ) * ((n + 1).factorial : ℝ) := by sorry

end QMatVecLB.CO2
