-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniformCorrectionPiece_jump_frame
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:06:24.432294+00:00
-- url     : https://prove2.me/submissions/6b158f0b-07a2-46ef-8c31-ce14561bcd6a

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
public import Theorems.hex_62.hex_ab.Thm_UnitaryProducts_PaperProof_allSampleCorrectorFamily_end_values
public import Theorems.hex_2b.hex_c3.Thm_UnitaryProducts_Paper_frameOp_eq_paper_value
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
theorem _root_.solution (T : ℝ) (N : ℕ)
    (H Hd : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    {w : ℝ} (hw : w < 2 * π) (hwidth : AllSampleWidth T N H hH w)
    {j : ℤ} (hj : 1 ≤ j) (hjN : j ≤ (N : ℤ)) :
    let Yr := allSampleCorrectorFamily T N H Hd hH
    let Yb := fun s ↦ frameOp ((T / N) • H s) (Hd s)
    Yr j (-(1/2)) - Yr (j - 1) (1/2) = (T/(N:ℝ)^2) •
      (Yb (((j:ℤ):ℝ)/N) - Yb (((j - 1):ℝ)/N)) := by
  intro Yr Yb
  dsimp only [Yr]
  rw [(allSampleCorrectorFamily_end_values T N H Hd hH hw hwidth (by omega :
    0 ≤ j ∧ j ≤ (N : ℤ))).1,
    (allSampleCorrectorFamily_end_values T N H Hd hH hw hwidth (by omega :
    0 ≤ (j - 1) ∧ (j - 1) ≤ (N : ℤ))).2]
  change (exponentialOperators _ _ _).2.2.1 - (exponentialOperators _ _ _).2.2.1 = _
  rw [← frameOp_eq_paper_value _ hw (hwidth _ (by omega)),
    ← frameOp_eq_paper_value _ hw (hwidth _ (by omega))]
  simp only [Yb, frameOp, ContinuousLinearMap.map_smul_of_tower, ← smul_sub,
    Int.cast_sub, Int.cast_one]
end UnitaryProducts.PaperProof
