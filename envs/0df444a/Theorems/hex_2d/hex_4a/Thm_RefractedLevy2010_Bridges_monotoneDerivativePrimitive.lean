-- Prove2me | Theorems.hex_2d.hex_4a.Thm_RefractedLevy2010_Bridges_monotoneDerivativePrimitive
-- name    : RefractedLevy2010.Bridges.monotoneDerivativePrimitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:03:04.128158+00:00
-- url     : https://prove2.me/theorems/2d4a961a-25f3-5660-9dac-3907d39f4085
-- title:
--   Recover a monotone locally Lipschitz function from its derivative up to the origin
-- statement:
--   Apply absolute continuity on compact intervals away from the origin; nonnegative derivatives bound the integrals uniformly as the lower endpoint decreases to zero.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.monotoneDerivativePrimitive (f : ℝ → ℝ) (hf : Monotone f)
    (hc : ContinuousWithinAt f (Ici 0) 0)
    (hlip : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b))
    (b : ℝ) (hb : 0 ≤ b) :
    IntegrableOn (deriv f) (Ioc 0 b) ∧
      (∫ x in Ioc (0 : ℝ) b, deriv f x) = f b-f 0  := by sorry
