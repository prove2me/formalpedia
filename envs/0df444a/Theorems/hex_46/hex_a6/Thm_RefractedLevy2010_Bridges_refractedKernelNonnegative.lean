-- Prove2me | Theorems.hex_46.hex_a6.Thm_RefractedLevy2010_Bridges_refractedKernelNonnegative
-- name    : RefractedLevy2010.Bridges.refractedKernelNonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:46:59.123174+00:00
-- url     : https://prove2.me/theorems/46a6fc8e-56d6-5b72-9208-de9fe90df2b6
-- title:
--   The refracted convolution kernel is nonnegative
-- statement:
--   Use monotonicity of the scale derivative and vanishing below the origin to make reverse convolutions zero.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Classical
noncomputable section

theorem RefractedLevy2010.Bridges.refractedKernelNonnegative (W V : ℝ → ℝ) (δ b x y : ℝ)
    (hδ : 0 ≤ δ) (hWm : Monotone W) (hW : ∀ z, 0 ≤ W z)
    (hV : ∀ z, 0 ≤ V z) (hV0 : ∀ z < 0, V z = 0) :
    0 ≤ kernel W V δ b x y  := by sorry
