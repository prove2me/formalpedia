-- Prove2me | Theorems.hex_1d.hex_41.Thm_RefractedLevy2010_Bridges_positiveScaleZLaplace
-- name    : RefractedLevy2010.Bridges.positiveScaleZLaplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:40:47.251221+00:00
-- url     : https://prove2.me/theorems/1d4156a6-c534-5c72-ae27-97eaddfe57f2
-- title:
--   Laplace transform of the classical Z scale primitive
-- statement:
--   Laplace transform of the classical Z scale primitive.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.positiveScaleZLaplace (W : ℝ → ℝ) (hWm : Measurable W) (hWn : ∀ x,0≤W x)
    (hWl : ∀ a>0, IntegrableOn W (Ioc 0 a))
    (q θ : ℝ) (hθ : 0<θ)
    (hI : IntegrableOn (fun x => Real.exp (-θ*x)*W x) (Ioi 0)) :
    IntegrableOn (fun x => Real.exp (-θ*x)*Z W q x) (Ioi 0) ∧
    tailLaplace (Z W q) θ 0 = 1/θ+q/θ*tailLaplace W θ 0  := by sorry
