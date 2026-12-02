-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unitPhysicalResidual_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:04:14.125461+00:00
-- url     : https://prove2.me/submissions/f532cd9a-406d-428a-af73-8014f39473ab

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Theorems.hex_a8.hex_71.Thm_UnitaryProducts_PaperProof_uniform_physical_residual_integral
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
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace
namespace UnitaryProducts.PaperProof
theorem _root_.solution {T : ℕ} (hT : 0 < T) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H) :
    (∫ t in (0 : ℝ)..T, ‖unitPhysicalResidual T H Hd hH t‖) =
      ∫ s in (0 : ℝ)..1,
        ‖uniformPieceResidual T T H (uniformCorrectionPiece T T H Hd hH) s‖ := by
  have ht : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  simpa only [unitPhysicalResidual, zero_div, div_self ht] using
    uniform_physical_residual_integral (N := T)
      (uniformPieceResidual T T H (uniformCorrectionPiece T T H Hd hH)) 0 T
end UnitaryProducts.PaperProof
