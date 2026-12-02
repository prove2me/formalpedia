-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frameOp_centered
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:14:04.999989+00:00
-- url     : https://prove2.me/submissions/39bb62ba-bbf2-4265-8bc8-5f15742d163c

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Theorems.hex_e3.hex_f4.Thm_UnitaryProducts_PaperProof_frameOp_one
public import Theorems.hex_86.hex_8e.Thm_UnitaryProducts_PaperProof_frameOp_sub_smul_one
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
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H D : 𝕄} (hH : H.IsHermitian) {w : ℝ}
    (hw : w < 2 * π) (hwidth : ∀ p q, |hH.eigenvalues p - hH.eigenvalues q| ≤ w)
    (a b : ℝ) :
    frameOp (H - a • (1 : 𝕄)) (D - b • (1 : 𝕄)) =
      frameOp H D - (b / 12 : ℝ) • (1 : 𝕄) := by
  have had : frameOp (H - a • (1 : 𝕄)) (D - b • (1 : 𝕄)) =
      frameOp H (D - b • (1 : 𝕄)) := by
    simpa only [Complex.coe_smul] using frameOp_sub_smul_one H (a : ℂ) (D - b • (1 : 𝕄))
  rw [had]
  change positiveFrameSeries (adL H) (D - b • (1 : 𝕄)) = _
  rw [map_sub, ContinuousLinearMap.map_smul_of_tower]
  change frameOp H D - b • frameOp H (1 : 𝕄) = _
  rw [frameOp_one hH hw hwidth]
  congr 1
  simp only [← Complex.coe_smul, smul_smul, Complex.ofReal_div, Complex.ofReal_ofNat,
    mul_one_div]
end UnitaryProducts.PaperProof
