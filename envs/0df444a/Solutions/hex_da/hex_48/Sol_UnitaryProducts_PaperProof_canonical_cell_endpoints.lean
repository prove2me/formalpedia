-- Prove2me | solution 1 for UnitaryProducts.PaperProof.canonical_cell_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:04:26.396432+00:00
-- url     : https://prove2.me/submissions/732fa1fe-233a-40ec-b81c-6afd0923b3df

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Theorems.hex_1a.hex_b9.Thm_UnitaryProducts_PaperProof_lem_cell
public import Theorems.hex_f2.hex_f5.Thm_UnitaryProducts_PaperProof_cell_solution_eq_canonical
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_2b.hex_c3.Thm_UnitaryProducts_Paper_frameOp_eq_paper_value
public import Theorems.hex_3f.hex_0d.Thm_UnitaryProducts_Paper_hasSpectralWidth_iff
public import Theorems.hex_5e.hex_61.Thm_UnitaryProducts_Paper_paperFrameOp_eq_series


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 2 * π)
    {Ω : 𝕄} (hΩ : Ω.IsHermitian)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄) :
    (periodicCorrectorData Ω hΩ D).2.2 (-1 / 2) = (exponentialOperators Ω hΩ D).2.2.1 ∧
    (periodicCorrectorData Ω hΩ D).2.2 (1 / 2) = (exponentialOperators Ω hΩ D).2.2.1 := by
  obtain ⟨Y, hc, hd, hl, hr, _⟩ :=
    lem_cell hw₀ hw hΩ ((hasSpectralWidth_iff hΩ).2 hwidth) D
  rw [paperFrameOp_eq_series hΩ hw hwidth D] at hl hr
  rw [frameOp_eq_paper_value hΩ hw hwidth D] at hl
  have he := cell_solution_eq_canonical hΩ hc.continuousOn hd hl
  exact ⟨(he (by constructor <;> norm_num)).symm.trans hl,
    (he (by constructor <;> norm_num)).symm.trans
      (hr.trans (frameOp_eq_paper_value hΩ hw hwidth D))⟩
end UnitaryProducts.PaperProof
