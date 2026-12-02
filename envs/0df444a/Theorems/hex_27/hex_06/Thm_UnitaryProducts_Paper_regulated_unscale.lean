-- Prove2me | Theorems.hex_27.hex_06.Thm_UnitaryProducts_Paper_regulated_unscale
-- name    : UnitaryProducts.Paper.regulated_unscale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:26:40.834476+00:00
-- url     : https://prove2.me/theorems/2706bf5d-c59e-5c68-b46f-1bd517f86865
-- title:
--   Paper: regulated unscale
-- statement:
--   Supports the bridge `midpoint_product_error_and_infimum_of_path`: a regulated family on
--   $[0,T]$ gives a regulated path $s\mapsto G(Ts)$ on $[0,1]$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L130-L132
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L130-L132

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.regulated_unscale {G : ℝ → 𝕄} {T : ℝ} (hT : 0 < T) (h : IsRegulated G 0 T) :
    IsRegulated (fun s ↦ G (T * s)) 0 1 := by sorry
