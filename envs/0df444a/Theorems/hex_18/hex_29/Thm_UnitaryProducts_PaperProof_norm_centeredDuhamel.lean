-- Prove2me | Theorems.hex_18.hex_29.Thm_UnitaryProducts_PaperProof_norm_centeredDuhamel
-- name    : UnitaryProducts.PaperProof.norm_centeredDuhamel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:21:16.315021+00:00
-- url     : https://prove2.me/theorems/18298b4a-ac65-5c26-b211-5bef838235b2
-- title:
--   Paper Proof: norm centered Duhamel
-- statement:
--   The two unitary half evolutions preserve the norm of the centered average.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L77-L79
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L77-L79

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.norm_centeredDuhamel [NeZero d] {Θ : 𝕄} (hΘ : Θ.IsHermitian) (Ωd : 𝕄) :
    ‖centeredDuhamel Θ Ωd‖ = ‖evolDeriv Θ Ωd‖ := by sorry
