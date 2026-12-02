-- Prove2me | Theorems.hex_17.hex_55.Thm_UnitaryProducts_PaperProof_scalar_shift_eigenvalues
-- name    : UnitaryProducts.PaperProof.scalar_shift_eigenvalues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:36.071529+00:00
-- url     : https://prove2.me/theorems/1755a4b3-186a-5d1b-99f9-8861b75ab949
-- title:
--   Paper Proof: scalar shift eigenvalues
-- statement:
--   Subtracting a real scalar translates the full Hermitian spectrum.
--   In particular all eigenvalue differences are preserved.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L225-L229
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L225-L229

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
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

theorem UnitaryProducts.PaperProof.scalar_shift_eigenvalues {H : 𝕄} (hH : H.IsHermitian) (b : ℝ)
    (hB : (H - b • (1 : 𝕄)).IsHermitian) :
    Set.range hB.eigenvalues = (fun x : ℝ ↦ x - b) '' Set.range hH.eigenvalues := by sorry
