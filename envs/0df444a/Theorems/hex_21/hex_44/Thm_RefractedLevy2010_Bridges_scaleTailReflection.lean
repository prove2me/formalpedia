-- Prove2me | Theorems.hex_21.hex_44.Thm_RefractedLevy2010_Bridges_scaleTailReflection
-- name    : RefractedLevy2010.Bridges.scaleTailReflection
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:29:19.623092+00:00
-- url     : https://prove2.me/theorems/21448672-62f6-5ebf-a10e-202fc10aa306
-- title:
--   Reflected tail integral of a scale function
-- statement:
--   Reflect the upper half-line through the starting reserve and use the vanishing scale function on negative arguments. The integral is the ordinary scale primitive, including if the start lies below the threshold.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set

theorem RefractedLevy2010.Bridges.scaleTailReflection (V : ℝ → ℝ) (h0 : ∀ y < 0, V y = 0)
    (hc : ContinuousOn V (Ici 0)) (x b : ℝ) :
    IntegrableOn (fun y => V (x-y)) (Ioi b) ∧
      (∫ y in Ioi b, V (x-y)) = ∫ y in (0 : ℝ)..(x-b), V y  := by sorry
