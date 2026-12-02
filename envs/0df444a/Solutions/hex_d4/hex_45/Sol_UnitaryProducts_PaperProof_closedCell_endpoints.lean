-- Prove2me | solution 1 for UnitaryProducts.PaperProof.closedCell_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:59:11.163166+00:00
-- url     : https://prove2.me/submissions/ab045ab8-8bc6-490e-8643-0462a0ed1451

module
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Theorems.hex_a7.hex_b6.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_endpoints
public import Theorems.hex_79.hex_a7.Thm_UnitaryProducts_PaperProof_corrector_end_eigenbasis_entry
public import Theorems.hex_2b.hex_c3.Thm_UnitaryProducts_Paper_frameOp_eq_paper_value
public import Theorems.hex_70.hex_79.Thm_UnitaryProducts_Paper_spectralMultiplier_eigenbasis_entry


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
theorem _root_.solution {w : ℝ} (hw : w < 2 * π) {Ω : 𝕄}
    (hΩ : Ω.IsHermitian)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w)
    (D : 𝕄) : closedCell Ω hΩ D (-1 / 2) = frameOp Ω D ∧
      closedCell Ω hΩ D (1 / 2) = frameOp Ω D := by
  rw [frameOp_eq_paper_value hΩ hw hwidth D]
  let U : 𝕄 := hΩ.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ 𝕄 hΩ.eigenvectorUnitary
  constructor <;> apply e.symm.injective
  · change star U * closedCell Ω hΩ D (-1 / 2) * U = _
    ext p q
    rw [closedCell, spectralMultiplier_eigenbasis_entry,
      (closedCellMultiplier_endpoints ((hwidth p q).trans_lt hw)).2]
    exact (corrector_end_eigenbasis_entry hΩ D p q ((hwidth p q).trans_lt hw)).symm
  · change star U * closedCell Ω hΩ D (1 / 2) * U = _
    ext p q
    rw [closedCell, spectralMultiplier_eigenbasis_entry,
      (closedCellMultiplier_endpoints ((hwidth p q).trans_lt hw)).1]
    exact (corrector_end_eigenbasis_entry hΩ D p q ((hwidth p q).trans_lt hw)).symm
end UnitaryProducts.PaperProof
