-- Prove2me | Theorems.hex_34.hex_60.Thm_UnitaryProducts_Paper_unit_sample_mem
-- name    : UnitaryProducts.Paper.unit_sample_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:28:40.307721+00:00
-- url     : https://prove2.me/theorems/3460f393-4be2-5c32-94ea-ec5b362d35e9
-- title:
--   Paper: unit sample mem
-- statement:
--   The sample points $j/N$, $j < N$, lie in $[0,1]$; this lets the width hypotheses name the
--   eigenvalues of $H(j/N)$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L42-L44
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L42-L44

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

theorem UnitaryProducts.Paper.unit_sample_mem {N j : ℕ} (hjN : j < N) : (j : ℝ) / N ∈ Icc (0 : ℝ) 1 := by sorry
