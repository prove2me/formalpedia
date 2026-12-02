-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_center_multiplier_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:01.04005+00:00
-- url     : https://prove2.me/submissions/e5abd727-f0c2-4204-b385-b706628b61f7

module
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Theorems.hex_d2.hex_19.Thm_UnitaryProducts_PaperProof_neg_closedCellMultiplier_center_partialFractions
public import Theorems.hex_b4.hex_9f.Thm_UnitaryProducts_PaperProof_closedCell_eq_integralCell
public import Theorems.hex_32.hex_c2.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameBound
public import Theorems.hex_0f.hex_e1.Thm_UnitaryProducts_PaperProof_cellConstant_eq_partialFractions
public import Theorems.hex_b7.hex_22.Thm_UnitaryProducts_PaperProof_integralCellCenter_norm
public import Theorems.hex_05.hex_af.Thm_UnitaryProducts_PaperProof_integralCell_zero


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
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    {Ω : 𝕄} (hΩ : Ω.IsHermitian)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄) :
    ‖closedCell Ω hΩ D 0‖ =
        ‖complexSpectralMultiplier Ω hΩ (closedCellMultiplier 0) D‖ ∧
    ‖complexSpectralMultiplier Ω hΩ (closedCellMultiplier 0) D‖ ≤
        -(closedCellMultiplier 0 w).re * ‖D‖ ∧
    -(closedCellMultiplier 0 w).re = cellConstant w := by
  have hcenter : -(closedCellMultiplier 0 w).re = cellConstant w := by
    have hwabs : |w| < 2 * π := by rwa [abs_of_nonneg hw0]
    exact (neg_closedCellMultiplier_center_partialFractions hwabs).trans
      (cellConstant_eq_partialFractions hwabs).symm
  refine ⟨rfl, ?_, hcenter⟩
  rw [hcenter, cellConstant_eq_frameBound hw0 hw]
  change ‖closedCell Ω hΩ D 0‖ ≤ _
  rw [closedCell_eq_integralCell hw hΩ hwidth D 0, integralCell_zero]
  exact integralCellCenter_norm hw hΩ hwidth D
end UnitaryProducts.PaperProof
