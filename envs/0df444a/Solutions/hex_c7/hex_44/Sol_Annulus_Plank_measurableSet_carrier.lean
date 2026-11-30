-- Prove2me | solution 1 for Annulus.Plank.measurableSet_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:44.457323+00:00
-- url     : https://prove2.me/submissions/a5d25994-fc4a-4e25-a480-d7213157ce7f

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
namespace Plank
theorem _root_.solution (P : Plank) : MeasurableSet P.carrier := by
  have h : P.carrier = {x | P.a ≤ inner ℝ x P.n} ∩ {x | inner ℝ x P.n ≤ P.b} := rfl
  rw [h]
  exact ((isClosed_le continuous_const (continuous_id.inner continuous_const)).inter
    (isClosed_le (continuous_id.inner continuous_const) continuous_const)).measurableSet
end Plank
end Annulus
