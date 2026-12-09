-- Prove2me | Theorems.hex_14.hex_31.Thm_Noba2021_Bridges_gaussianAffineLipschitzStep
-- name    : Noba2021.Bridges.gaussianAffineLipschitzStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:21:05.247892+00:00
-- url     : https://prove2.me/theorems/14312fd7-f171-52bd-8dcc-f49e8f1c5e33
-- title:
--   Actual drifted Gaussian first-order step and mean shift bound
-- statement:
--   Use the affine kernel map and its finite moments to transfer the Taylor estimate. The mean absolute shift also controls the mixed finite-jump correction.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_a5.hex_58.Thm_Noba2021_Bridges_gaussianDriftAffineKernel
import Theorems.hex_56.hex_79.Thm_Noba2021_Bridges_driftGaussianUniformStep
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.gaussianAffineLipschitzStep (v : ℝ≥0) (b C E : ℝ) (hC : 0≤C) (hE : 0≤E)
    (w d e : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (he : ∀ x, |e x|≤E)
    (hT : ∀ x y, |w (x+y)-w x-d x*y-e x/2*y^2|≤C*|y|^3)
    (t : ℝ≥0) :
    let N := gaussianReal 0 v
    let G := gaussianReal (b*(t:ℝ)) (t*v)
    let T := (t:ℝ)
    let c₁ := ∫ z, |z| ∂N
    let c₃ := ∫ z, |z|^3 ∂N
    Integrable (fun z : ℝ => z) G ∧ (∫ z, |z| ∂G)≤|b*T|+(Real.sqrt T)*c₁ ∧
    ∀ x, Integrable (fun z => w (x+z)) G ∧
      |(∫ z, w (x+z) ∂G)-w x-T*(b*d x+e x/2*(v:ℝ))|≤
        E/2*(b*T)^2+4*C*(|b*T|^3+(Real.sqrt T)^3*c₃) := by sorry
