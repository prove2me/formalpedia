-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cellConstant_eq_frameMult
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:29:03.586863+00:00
-- url     : https://prove2.me/submissions/e20983c5-b596-46cf-9d0e-3e576346cea7

module
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Theorems.hex_b0.hex_94.Thm_UnitaryProducts_PaperProof_closedCell_cot_difference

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
    cellConstant x = frameMult x - frameMult (x / 2) / 2 := by
  by_cases hx0 : x = 0
  · subst x
    norm_num [cellConstant, frameMult]
  have hhalf : x / 2 ≠ 0 := div_ne_zero hx0 (by norm_num)
  have hcot := closedCell_cot_difference hx0 hx
  rw [cellConstant, if_neg hx0, frameMult, if_neg hx0, frameMult, if_neg hhalf]
  rw [show x / 2 / 2 = x / 4 by ring]
  have hcoteq : Real.cot (x / 4) = Real.cot (x / 2) + 1 / Real.sin (x / 2) := by
    linarith [hcot]
  rw [hcoteq]
  field_simp
  ring
end UnitaryProducts.PaperProof
