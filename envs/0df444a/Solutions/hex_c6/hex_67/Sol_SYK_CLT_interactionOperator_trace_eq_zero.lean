-- Prove2me | solution 1 for SYK.CLT.interactionOperator_trace_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:03:00.51644+00:00
-- url     : https://prove2.me/submissions/b88aae78-c813-47f6-b0b1-174b8c3b3320

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Theorems.hex_36.hex_d4.Thm_SYK_MajoranaSystem_interactionOperator_mul_generator_of_mem
public import Theorems.hex_c7.hex_32.Thm_SYK_MajoranaSystem_majorana_sq


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT
variable {d : Type*} [Fintype d] [DecidableEq d]
namespace SYK.CLT
theorem _root_.solution (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ))
    (s : InteractionIndex P.N P.q) :
    Matrix.trace (M.interactionOperator s) = 0 := by
  classical
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [s.2]; exact P.q_pos)
  have hanti := M.interactionOperator_mul_generator_of_mem P.q_even s i hi
  have hconj : M.ψ i * M.interactionOperator s * M.ψ i =
      -M.interactionOperator s := by
    rw [mul_assoc, hanti, mul_neg, ← mul_assoc, M.majorana_sq, one_mul]
  have hcycle : Matrix.trace (M.ψ i * M.interactionOperator s * M.ψ i) =
      Matrix.trace (M.interactionOperator s) := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, M.majorana_sq, one_mul]
  have htrace : Matrix.trace (M.interactionOperator s) =
      -Matrix.trace (M.interactionOperator s) := by
    calc
      _ = Matrix.trace (M.ψ i * M.interactionOperator s * M.ψ i) := hcycle.symm
      _ = Matrix.trace (-M.interactionOperator s) := congrArg Matrix.trace hconj
      _ = _ := Matrix.trace_neg _
  exact CharZero.eq_neg_self_iff.mp htrace
end SYK.CLT
