-- Prove2me | Theorems.hex_1b.hex_ca.Thm_UnitaryProducts_Corrector_cot_form_eq_partialFractions
-- name    : UnitaryProducts.Corrector.cot_form_eq_partialFractions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:18.431352+00:00
-- url     : https://prove2.me/theorems/1bca4c99-3121-52cc-8455-eb8d996c83b6
-- title:
--   Corrector: cot form eq partial Fractions
-- statement:
--   Partial fractions of the frame multiplier away from all integral resonances: for
--   $x \notin 2\pi\mathbb Z$, $(1 - (x/2)\cot(x/2))/x^2 = \sum_{n \ge 1} 2/(4\pi^2 n^2 - x^2)$,
--   the partial-fraction series of $\mathcal N$. It is Mathlib's `cot_series_rep` rescaled.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L362-L387
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L362-L387

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector

theorem UnitaryProducts.Corrector.cot_form_eq_partialFractions {x : ℝ} (hx : ∀ n : ℤ, x ≠ 2*π*n) :
    (1 - (x / 2) * Real.cot (x / 2)) / x ^ 2 = ∑' n : ℕ+, 2/(4*π^2*(n : ℝ)^2-x^2) := by sorry
