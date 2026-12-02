-- Prove2me | solution 1 for UnitaryProducts.PaperProof.neg_closedCellMultiplier_center_partialFractions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:58:57.17867+00:00
-- url     : https://prove2.me/submissions/1b116845-0523-4eb2-b4ee-748dffac346c

module
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Theorems.hex_1f.hex_c8.Thm_UnitaryProducts_PaperProof_cell_center_value
public import Theorems.hex_0f.hex_e1.Thm_UnitaryProducts_PaperProof_cellConstant_eq_partialFractions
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
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    -(closedCellMultiplier 0 x).re = ∑' m : ℕ, (-1 : ℝ) ^ m *
      (2 / (4 * π ^ 2 * (m + 1 : ℝ) ^ 2 - x ^ 2)) := by
  have hc := cell_center_value x 1
  simp only [mul_one] at hc
  rw [hc]
  simpa using cellConstant_eq_partialFractions hx
end UnitaryProducts.PaperProof
