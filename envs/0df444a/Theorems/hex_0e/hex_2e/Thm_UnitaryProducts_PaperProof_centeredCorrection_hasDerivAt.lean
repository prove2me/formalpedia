-- Prove2me | Theorems.hex_0e.hex_2e.Thm_UnitaryProducts_PaperProof_centeredCorrection_hasDerivAt
-- name    : UnitaryProducts.PaperProof.centeredCorrection_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:08.575254+00:00
-- url     : https://prove2.me/theorems/0e2ef925-1b76-5d7d-816f-0760b5394813
-- title:
--   Paper Proof: centered Correction has Deriv At
-- statement:
--   The displayed variation-of-constants formula solves the cell equation for
--   every center value, with no width or Hermiticity assumption.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L154-L180
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L154-L180

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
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

theorem UnitaryProducts.PaperProof.centeredCorrection_hasDerivAt (Ω D C : 𝕄) (t : ℝ) :
    HasDerivAt (centeredCorrection Ω D C)
      (t • D - I • (Ω * centeredCorrection Ω D C t - centeredCorrection Ω D C t * Ω)) t := by sorry
