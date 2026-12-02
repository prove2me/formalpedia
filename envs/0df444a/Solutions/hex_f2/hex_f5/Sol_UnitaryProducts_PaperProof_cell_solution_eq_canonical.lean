-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_solution_eq_canonical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:35:25.429916+00:00
-- url     : https://prove2.me/submissions/0e70c8b8-6311-4ad3-9fc0-1668b4726a6a

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Theorems.hex_b4.hex_2e.Thm_UnitaryProducts_Dressed_frameExtension_zero
public import Theorems.hex_b3.hex_ad.Thm_UnitaryProducts_Paper_UnitStepsProse_hasDerivAt_periodic_corrector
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
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {Ω D : 𝕄} (hΩ : Ω.IsHermitian)
    {Y : ℝ → 𝕄} (hc : ContinuousOn Y (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hd : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt Y (τ • D - I • (Ω * Y τ - Y τ * Ω)) τ)
    (hi : Y (-1 / 2) = (exponentialOperators Ω hΩ D).2.2.1) :
    EqOn Y (periodicCorrectorData Ω hΩ D).2.2 (Icc (-1 / 2 : ℝ) (1 / 2)) := by
  let Z := (periodicCorrectorData Ω hΩ D).2.2
  let L : 𝕄 →L[ℂ] 𝕄 := I • adL Ω
  have hZ := hasDerivAt_periodic_corrector Ω hΩ D
  have hinit : Y (-1 / 2) = Z (-1 / 2) := by
    simpa [Z, periodicCorrectorData, exponentialOperators, neg_div,
      frameExtension_zero] using hi
  refine ODE_solution_unique_of_mem_Icc_right
    (v := fun τ X ↦ τ • D - L X) (s := fun _ ↦ univ) (K := ‖L‖₊)
    (fun τ _ ↦ ?_) hc (fun τ hτ ↦ (hd τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
    (fun _ _ ↦ mem_univ _) (fun τ _ ↦ (hZ τ).continuousAt.continuousWithinAt)
    (fun τ _ ↦ (hZ τ).hasDerivWithinAt) (fun _ _ ↦ mem_univ _) hinit
  simpa only [zero_add] using
    ((LipschitzWith.const (τ • D)).sub L.lipschitz).lipschitzOnWith
end UnitaryProducts.PaperProof
