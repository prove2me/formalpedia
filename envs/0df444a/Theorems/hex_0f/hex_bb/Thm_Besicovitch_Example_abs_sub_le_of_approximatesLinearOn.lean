-- Prove2me | Theorems.hex_0f.hex_bb.Thm_Besicovitch_Example_abs_sub_le_of_approximatesLinearOn
-- name    : Besicovitch.Example.abs_sub_le_of_approximatesLinearOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:03:11.506624+00:00
-- url     : https://prove2.me/theorems/0fbb2e3e-ec72-52bc-ac82-4c920f3ac8ed
-- title:
--   Example: abs sub le of approximates Linear On
-- statement:
--   A function approximated by a nonzero linear map `A` on `P` within `‖A‖ / 2` is bi-Lipschitz
--   from below on `P` with constant `|A 1| / 2`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L138-L150
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L138-L150

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.abs_sub_le_of_approximatesLinearOn {f₁ : ℝ → ℝ} {A : ℝ →L[ℝ] ℝ}
    {P : Set ℝ} (happ : ApproximatesLinearOn f₁ A P (‖A‖₊ / 2)) {x y : ℝ}
    (hx : x ∈ P) (hy : y ∈ P) :
    |A 1| / 2 * |x - y| ≤ |f₁ x - f₁ y| := by sorry
