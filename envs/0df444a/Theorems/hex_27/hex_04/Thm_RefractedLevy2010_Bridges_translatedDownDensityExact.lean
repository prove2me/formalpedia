-- Prove2me | Theorems.hex_27.hex_04.Thm_RefractedLevy2010_Bridges_translatedDownDensityExact
-- name    : RefractedLevy2010.Bridges.translatedDownDensityExact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:35:02.999596+00:00
-- url     : https://prove2.me/theorems/27046cfa-264f-5200-9488-0bfff4682965
-- title:
--   Exact normalized lower-killed density under translation
-- statement:
--   Factor out the common exponent and scale in the two branches after translating all levels.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.translatedDownDensityExact (W V : ℝ → ℝ) (δ b x y r c : ℝ) (hWc : W c ≠ 0)
    (hI : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi 0)) :
    let C := if b ≤ y then Real.exp (-r*y)/δ else tailLaplace (fun z => deriv W (z-y)) r b
    let D := Real.exp (r*c)/W c*tailLaplace (deriv W) r (b+c)
    let H := w W V δ (b+c) (x+c) 0/W c
    downDensity W V δ (b+c) r (x+c) (y+c) =
      if 0 ≤ y+c then H/D*C-kernel W V δ b x y else 0  := by sorry
