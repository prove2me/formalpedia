-- Prove2me | Theorems.hex_26.hex_e2.Thm_RefractedLevy2010_Bridges_rootTailAlgebra
-- name    : RefractedLevy2010.Bridges.rootTailAlgebra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:45:16.140947+00:00
-- url     : https://prove2.me/theorems/26e23161-e476-5926-ad3b-2ceebf852bea
-- title:
--   Exact scale tails at a positive shifted root
-- statement:
--   Evaluate the full scale Laplace transform and remove the compact primitive. Integrate the derivative against the exponential.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 700000

theorem RefractedLevy2010.Bridges.rootTailAlgebra {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (δ q r b : ℝ) (hδ : 0 < δ) (hq : 0 ≤ q) (hr : 0 < r) (hb : 0 ≤ b)
    (hrψ : X.ψ r-q = δ*r) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    let L := ∫ y in (0 : ℝ)..b, Real.exp (-r*y)*W y
    r * tailLaplace W r b = δ⁻¹-r*L ∧
    tailLaplace (deriv W) r b = δ⁻¹-r*L-Real.exp (-r*b)*W b  := by sorry
