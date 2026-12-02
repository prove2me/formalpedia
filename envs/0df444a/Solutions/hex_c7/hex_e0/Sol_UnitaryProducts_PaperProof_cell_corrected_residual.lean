-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_corrected_residual
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:03:59.121515+00:00
-- url     : https://prove2.me/submissions/a8a21ab0-79e3-450b-8c9b-dc4647f49a84

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Theorems.hex_50.hex_7e.Thm_UnitaryProducts_PaperProof_cell_residual_split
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
theorem _root_.solution {J : Set ℝ} (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    {K Kd Y : ℝ → 𝕄} {Ω D : 𝕄}
    (hd : ∀ s ∈ J, HasDerivWithinAt K (Kd s) J s)
    (hc : ContinuousOn Kd J) (hK : K 0 = Ω) (hKd : Kd 0 = D)
    {τ : ℝ} (hτ : τ ∈ J)
    (hY : HasDerivAt Y (τ • D - I • (Ω * Y τ - Y τ * Ω)) τ) :
    K τ - Ω - deriv Y τ - I • (K τ * Y τ - Y τ * Ω) =
      (∫ s in (0 : ℝ)..τ, Kd s - D) - I • ((K τ - Ω) * Y τ) := by
  rw [cell_residual_split hJ h0 hd hc hK hKd hτ, hY.deriv]
  simp only [sub_sub_cancel, sub_self, zero_add]
end UnitaryProducts.PaperProof
