-- Prove2me | Theorems.hex_44.hex_f2.Thm_UnitaryProducts_PaperProof_centeredDuhamel_add_commutator
-- name    : UnitaryProducts.PaperProof.centeredDuhamel_add_commutator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:21:19.382544+00:00
-- url     : https://prove2.me/theorems/44f2c6ce-abd6-5873-9d65-550f6dc765d2
-- title:
--   Paper Proof: centered Duhamel add commutator
-- statement:
--   The integral decomposition gives precisely `D = X + [Ω,Λ]`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L208-L211
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L208-L211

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

theorem UnitaryProducts.PaperProof.centeredDuhamel_add_commutator (Ω D : 𝕄) :
    D = centeredDuhamel Ω D + adL Ω (centeredRemainder Ω D) := by sorry
