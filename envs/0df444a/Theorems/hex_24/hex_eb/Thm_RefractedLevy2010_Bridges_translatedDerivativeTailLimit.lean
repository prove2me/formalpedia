-- Prove2me | Theorems.hex_24.hex_eb.Thm_RefractedLevy2010_Bridges_translatedDerivativeTailLimit
-- name    : RefractedLevy2010.Bridges.translatedDerivativeTailLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:21:16.854373+00:00
-- url     : https://prove2.me/theorems/24eb0984-f472-55d4-b4dc-9a95d98a6e98
-- title:
--   Normalized translated derivative tails converge under a larger root tilt
-- statement:
--   Integrate the scale tail by parts and use a uniform exponential majorant; no convergence of pointwise derivatives is needed.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 800000

theorem RefractedLevy2010.Bridges.translatedDerivativeTailLimit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q p r b : ℝ) (hq : 0 ≤ q) (hp : 0 < p) (hpr : p < r)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) (hWm : Measurable W)
    (hWn : ∀ x, 0 ≤ W x)
    (hI : IntegrableOn (fun z => Real.exp (-r*z)*W z) (Ioi 0))
    (an : ℕ → ℝ) (hAn : Tendsto an atTop atTop) (hWa : ∀ n, 0 < W (an n))
    (hPt : ∀ z, Tendsto (fun n => W (an n+z)/W (an n)) atTop (𝓝 (Real.exp (p*z))))
    (hB : ∀ᶠ n in atTop, ∀ z : ℝ, W (an n+z)/W (an n) ≤ 2*Real.exp (p*z)) :
    Tendsto (fun n => Real.exp (r*an n)/W (an n)*tailLaplace (deriv W) r (an n+b))
      atTop (𝓝 (p*Real.exp ((p-r)*b)/(r-p)))  := by sorry
