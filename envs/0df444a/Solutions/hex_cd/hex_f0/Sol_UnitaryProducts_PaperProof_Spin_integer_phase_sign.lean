-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.integer_phase_sign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:23:58.23536+00:00
-- url     : https://prove2.me/submissions/4c026110-1952-4ac8-8401-5ea9d47dd162

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (T : ℕ) :
    Complex.exp (I * ((π * T : ℝ) : ℂ)) = (-1 : ℂ) ^ T ∧
      Complex.exp (I * ((-(π * T) : ℝ) : ℂ)) = (-1 : ℂ) ^ T := by
  constructor
  · have heq : I * ((π * T : ℝ) : ℂ) = (T : ℂ) * ((π : ℂ) * I) := by
      push_cast
      ring
    rw [heq, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  · have heq : I * ((-(π * T) : ℝ) : ℂ) = (T : ℂ) * (-((π : ℂ) * I)) := by
      push_cast
      ring
    rw [heq, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
end UnitaryProducts.PaperProof.Spin
