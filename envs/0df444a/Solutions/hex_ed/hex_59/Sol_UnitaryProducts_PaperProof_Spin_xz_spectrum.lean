-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.xz_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:22:34.546504+00:00
-- url     : https://prove2.me/submissions/0159afbf-3548-46b4-9696-a3d03106d0a5

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_2d.hex_98.Thm_UnitaryProducts_PaperProof_Spin_spectrum_pair_of_trace_det
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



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
theorem _root_.solution (a b : ℝ) :
    spectrum ℂ (xz a b) =
      {((Real.sqrt (a ^ 2 + b ^ 2) : ℝ) : ℂ), -((Real.sqrt (a ^ 2 + b ^ 2) : ℝ) : ℂ)} := by
  apply spectrum_pair_of_trace_det
  · simp [Matrix.trace, xz, X, Z, Fin.sum_univ_two]
  · have hr : (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
      exact_mod_cast Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))
    simp [xz, X, Z, Matrix.det_fin_two, Complex.real_smul]
    linear_combination hr
end UnitaryProducts.PaperProof.Spin
