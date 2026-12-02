-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.xz_relations
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:38:53.742289+00:00
-- url     : https://prove2.me/submissions/cb51e237-5d1e-46ad-99d9-4e30dfeb8e0f

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_34.hex_a2.Thm_UnitaryProducts_PaperProof_Spin_pauli_relations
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
theorem _root_.solution (a b : ℝ) : (xz a b).IsHermitian ∧
    xz a b * xz a b = (a ^ 2 + b ^ 2 : ℝ) • 1 := by
  constructor
  · exact Matrix.isHermitian_iff_isSelfAdjoint.mpr
      (((show IsSelfAdjoint a from rfl).smul pauli_relations.1.isSelfAdjoint).add
        ((show IsSelfAdjoint b from rfl).smul pauli_relations.2.2.1.isSelfAdjoint))
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [xz, X, Z, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul] <;> ring
end UnitaryProducts.PaperProof.Spin
