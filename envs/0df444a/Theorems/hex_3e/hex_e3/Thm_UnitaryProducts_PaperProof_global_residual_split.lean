-- Prove2me | Theorems.hex_3e.hex_e3.Thm_UnitaryProducts_PaperProof_global_residual_split
-- name    : UnitaryProducts.PaperProof.global_residual_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:35:10.158151+00:00
-- url     : https://prove2.me/theorems/3ee3090e-ee28-5e6e-b52b-336a247f66e5
-- title:
--   Paper Proof: global residual split
-- statement:
--   Section 4, equation `eq:corrected-residual`: split the global residual
--   into the corrector equation, Taylor remainder, and generator-error product.
--   The identity is pointwise and imposes no differentiability assumptions.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L30-L35
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L30-L35

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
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

theorem UnitaryProducts.PaperProof.global_residual_split (K G L Y Yd : 𝕄) :
    K - G - Yd - I • (K * Y - Y * G) =
      (L - Yd - I • (G * Y - Y * G)) + (K - G - L) -
        I • ((K - G) * Y) := by sorry
