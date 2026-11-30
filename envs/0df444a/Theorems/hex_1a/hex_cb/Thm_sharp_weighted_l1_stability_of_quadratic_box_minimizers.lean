-- Prove2me | Theorems.hex_1a.hex_cb.Thm_sharp_weighted_l1_stability_of_quadratic_box_minimizers
-- name    : sharp_weighted_l1_stability_of_quadratic_box_minimizers
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:43:07.418732+00:00
-- url     : https://prove2.me/theorems/1acb221f-73f8-5a63-a923-1d577e5497b3
-- title:
--   Sharp weighted ℓ¹ stability of quadratic box minimizers
-- statement:
--   For a real symmetric positive definite quadratic form with spectral band [a,b], positive weights w, and any two minimizers of a common box quadratic constrained at their respective weighted totals, their weighted ℓ¹ distance is between the absolute total change and (a+b)/(2√(ab)) times that change. Every ratio κ≥1 admits a two-dimensional example with both endpoints strictly inside the box and equality in the upper bound.
-- source:
--   Formalized research result, inventory entry S03-01.

import Definitions.hex_ae.hex_59.Def_B66S0301
open scoped BigOperators
open QuadraticBox

theorem sharp_weighted_l1_stability_of_quadratic_box_minimizers : (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (H : Mat ι) (w c lo hi x y : Vec ι) (a b : ℝ), Positive H → 0<a → a≤b → band H a b → (∀ i,0<w i) → minimizes H w c lo hi x → minimizes H w c lo hi y → |dot w y-dot w x|≤length w (y-x) ∧ length w (y-x)≤constant a b*|dot w y-dot w x|) ∧ (∀ κ : ℝ,1≤κ → sharpAt κ) := by sorry
