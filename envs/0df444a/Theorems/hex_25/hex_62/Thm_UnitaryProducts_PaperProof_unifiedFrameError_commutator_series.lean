-- Prove2me | Theorems.hex_25.hex_62.Thm_UnitaryProducts_PaperProof_unifiedFrameError_commutator_series
-- name    : UnitaryProducts.PaperProof.unifiedFrameError_commutator_series
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:47.611017+00:00
-- url     : https://prove2.me/theorems/25629aba-c66d-50da-9c95-33a7d6d10a9b
-- title:
--   Paper Proof: unified Frame Error commutator series
-- statement:
--   The literal infinite Jacobi telescope in Lemma A.3.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L182-L194
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L182-L194

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.unifiedFrameError_commutator_series [NeZero d] (Ω B D : 𝕄)
    (ha : ‖I • adL Ω‖ < 2 * π) :
    unifiedFrameError Ω (adL Ω B) D = ∑' n : ℕ,
      ((frameCoeff (n + 1) : ℝ) : ℂ) •
        ((adL Ω ^ (n + 1)) (adL B D) - adL B ((adL Ω ^ (n + 1)) D)) := by sorry
