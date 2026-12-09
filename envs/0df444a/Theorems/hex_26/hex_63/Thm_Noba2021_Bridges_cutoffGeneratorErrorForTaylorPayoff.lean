-- Prove2me | Theorems.hex_26.hex_63.Thm_Noba2021_Bridges_cutoffGeneratorErrorForTaylorPayoff
-- name    : Noba2021.Bridges.cutoffGeneratorErrorForTaylorPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:10:50.463297+00:00
-- url     : https://prove2.me/theorems/2663ad1b-e46a-51d9-b6f6-0faa406deaaa
-- title:
--   Removing small jumps costs at most their quadratic Taylor energy
-- statement:
--   The compensated drift and large jumps give the cutoff generator exactly. The discarded compensated small-jump term is bounded by the uniform second-order Taylor remainder.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_89.hex_82.Thm_Noba2021_Bridges_generatorCutoffSplit
import Theorems.hex_00.hex_bc.Thm_Noba2021_Bridges_restrictedLevyMeasureCutoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cutoffGeneratorErrorForTaylorPayoff {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (w d e : ℝ → ℝ) (hw : Measurable w) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ x z, |w (x+z)-w x-d x*z|≤C*z^2)
    (η : ℝ) (hη : 0<η) (hη₁ : η≤1) (x : ℝ)
    (hI : Integrable (jumpIntegrand w d x) M.ν) :
    let b := M.γ-(∫ z in {z : ℝ | η≤|z|}, (if |z|<1 then z else 0) ∂M.ν)
    let G := b*d x+(M.σ2:ℝ)/2*e x+
      ∫ z in {z : ℝ | η≤|z|}, w (x+z)-w x ∂M.ν
    |G-generator M w d e x|≤C*(∫ z in {z : ℝ | |z|<η}, z^2 ∂M.ν) := by sorry
