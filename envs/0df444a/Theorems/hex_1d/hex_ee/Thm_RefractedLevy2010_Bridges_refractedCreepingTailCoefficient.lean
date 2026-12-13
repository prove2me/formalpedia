-- Prove2me | Theorems.hex_1d.hex_ee.Thm_RefractedLevy2010_Bridges_refractedCreepingTailCoefficient
-- name    : RefractedLevy2010.Bridges.refractedCreepingTailCoefficient
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:06:25.45219+00:00
-- url     : https://prove2.me/theorems/1deef466-b212-55a6-a384-1c4eefbdab55
-- title:
--   The refracted tail coefficient is a boundary-subtracted weighted scale primitive
-- statement:
--   The refracted tail coefficient is a boundary-subtracted weighted scale primitive.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.refractedCreepingTailCoefficient {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬(X.BoundedVariation ∧ X.drift≤0))
    (δ q r b y : ℝ) (hδ : 0<δ) (hq : 0≤q) (hr : 0<r) (hb : 0≤b) (hy : 0≤y)
    (hyb : y≠b) (hψ : X.ψ r-q=δ*r)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    let C := if b≤y then Real.exp (-r*y)/δ
      else tailLaplace (fun z => deriv W (z-y)) r b
    C = r*tailLaplace (fun z => W (z-y)) r b-Real.exp (-r*b)*W (b-y)  := by sorry
