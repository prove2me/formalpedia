-- Prove2me | Theorems.hex_0c.hex_9e.Thm_RMT_matrixBernstein_lieb_recursion_pi_with_shift
-- name    : RMT.matrixBernstein_lieb_recursion_pi_with_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:20.616863+00:00
-- url     : https://prove2.me/theorems/0c9e6ba2-2394-5851-b33b-d4871ebd8b40
-- title:
--   RMT: matrix Bernstein lieb recursion pi with shift
-- statement:
--   Finite product-space HDP Step 2 with an initial Hermitian shift.
--
--   This is the product-law version of the recursive argument leading to HDP (5.17): split off one
--   coordinate, apply the induction hypothesis to the tail with shift `H + λX₀`, then apply
--   Lemma 5.4.9 once more to `X₀`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L720-L905
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L720-L905

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72

theorem RMT.matrixBernstein_lieb_recursion_pi_with_shift {n N : ℕ}
    (μs : Fin N → Measure (Matrix (Fin n) (Fin n) ℝ))
    [∀ i, IsProbabilityMeasure (μs i)] {K l : ℝ}
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian)
    (h_integrable :
      ∀ i, Integrable (fun A : Matrix (Fin n) (Fin n) ℝ => A) (μs i))
    (h_symmetric : ∀ i, ∀ᵐ A ∂μs i, A.IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ A ∂μs i, ‖A‖ ≤ K)
    (htrace_int :
      Integrable
        (fun p : Fin N → Matrix (Fin n) (Fin n) ℝ =>
          Matrix.trace
            (NormedSpace.exp (H + l • matrixBernsteinSum matrixBernsteinPiFamily p)))
        (Measure.pi μs)) :
    ∫ p : Fin N → Matrix (Fin n) (Fin n) ℝ,
        Matrix.trace
          (NormedSpace.exp (H + l • matrixBernsteinSum matrixBernsteinPiFamily p))
        ∂Measure.pi μs ≤
      Matrix.trace
        (NormedSpace.exp
          (H + matrixBernsteinLogMgfSum (Measure.pi μs) matrixBernsteinPiFamily l)) := by sorry
