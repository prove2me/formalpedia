-- Prove2me | Theorems.hex_42.hex_e7.Thm_UnitaryProducts_Paper_rounded_clock_half_step_split
-- name    : UnitaryProducts.Paper.rounded_clock_half_step_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:33:36.988522+00:00
-- url     : https://prove2.me/theorems/42e7948c-2677-5cb2-b5c1-2c864d7d67f2
-- title:
--   Paper: rounded clock half step split
-- statement:
--   The exponential identity used in the second line of (2.5) (`eq:rounded`): split the initial
--   half step as a full forward step followed by a backward half step.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L182-L185
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L182-L185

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

theorem UnitaryProducts.Paper.rounded_clock_half_step_split (A : 𝕄) (T : ℝ) (N : ℕ) :
    UnitaryProducts.evol A (T/(2*N)) =
      UnitaryProducts.evol A (T/N) * UnitaryProducts.evol A (-(T/(2*N))) := by sorry
