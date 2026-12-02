-- Prove2me | Theorems.hex_29.hex_c0.Thm_UnitaryProducts_Paper_rounded_clock_product_eq_unitProduct
-- name    : UnitaryProducts.Paper.rounded_clock_product_eq_unitProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:29:52.612044+00:00
-- url     : https://prove2.me/theorems/29c05be3-8287-5ec6-89e2-12735658d5bb
-- title:
--   Paper: rounded clock product eq unit Product
-- statement:
--   The third line of (2.5) (`eq:rounded`): the $N$ full factors are the $N$-step product of
--   Definition 2.3.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L213-L219
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L213-L219

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.rounded_clock_product_eq_unitProduct (H : ℝ → 𝕄) (T : ℝ) (N : ℕ) :
    UnitaryProducts.evol (H 1) (T/(2*N)) *
        UnitaryProducts.pieceProduct (fun _ ↦ T/N) (fun j : ℕ ↦ H (j/N)) N *
        UnitaryProducts.evol (H 0) (-(T/(2*N))) =
      UnitaryProducts.evol (H 1) (T/(2*N)) * (unitProduct (fun s ↦ (T/N) • H s) N).1 *
        UnitaryProducts.evol (H 0) (-(T/(2*N))) := by sorry
