-- Prove2me | Theorems.hex_22.hex_6f.Thm_CohnElkies_lowerStripGammaOuter_integrable_of_exp_integrable
-- name    : CohnElkies.lowerStripGammaOuter_integrable_of_exp_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:52.959427+00:00
-- url     : https://prove2.me/theorems/226f8516-d376-4d73-980f-bc841ef6a2a2
-- title:
--   CohnElkies.lowerStripGammaOuter_integrable_of_exp_integrable
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | SpherePacking | external Lean 4.33.1 validation; bundle SHA256 ecca43e9570778e44777003bd5984d4ec94cd395fce5324c69b88ac50ad79ed2

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter MeasureTheory Set
open scoped FourierTransform Interval RealInnerProductSpace Topology

theorem CohnElkies.lowerStripGammaOuter_integrable_of_exp_integrable
    {ℓ R : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ)
    (hgamma : Integrable
      (fun y : ℝ =>
        Real.exp (-(Real.pi / (2 * ℓ)) * |y|) *
          lowerGammaBoundaryLog ℓ R y)) :
    Integrable
      (fun y : ℝ =>
        stripRegularizedHolomorphicPoissonKernel ℓ z y *
          (lowerGammaBoundaryLog ℓ R y : ℂ)) := by sorry
