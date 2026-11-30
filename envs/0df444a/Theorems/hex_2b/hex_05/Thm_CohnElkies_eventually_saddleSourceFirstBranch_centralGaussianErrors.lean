-- Prove2me | Theorems.hex_2b.hex_05.Thm_CohnElkies_eventually_saddleSourceFirstBranch_centralGaussianErrors
-- name    : CohnElkies.eventually_saddleSourceFirstBranch_centralGaussianErrors
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:59.395342+00:00
-- url     : https://prove2.me/theorems/2b05df2b-53dc-4da1-a836-cf0caae2e25e
-- title:
--   CohnElkies.eventually_saddleSourceFirstBranch_centralGaussianErrors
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
open Filter Set MeasureTheory intervalIntegral
open scoped Topology

theorem CohnElkies.eventually_saddleSourceFirstBranch_centralGaussianErrors :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ κ : ℝ, 0 < κ →
        ∀ᶠ ℓ : ℝ in atTop,
          ∀ u : ℝ, -1 < u → u ≤ 1 + ε / 2 →
            Real.log ℓ / 4 ≤ ℓ * (1 + u) →
              (‖∫ T : ℝ in
                Icc (-(saddleSourceFirstBranchCentralRadius ε ℓ u))
                    (saddleSourceFirstBranchCentralRadius ε ℓ u),
                  (saddleSourceCenteredPlusIntegrand ε ℓ u
                    (saddleSourceStationaryLogRadius ε ℓ u) T -
                      saddleSourceGaussianPlusIntegrand ε ℓ u T)‖ <
                κ * ‖plusPolynomial ε (Complex.I * (u : ℂ))‖ *
                  (∫ T : ℝ, saddleSourceGaussianKernel ε ℓ u T)) ∧
              (1 + ε / 4 ≤ u →
                ‖∫ T : ℝ in
                  Icc (-(saddleSourceFirstBranchCentralRadius ε ℓ u))
                      (saddleSourceFirstBranchCentralRadius ε ℓ u),
                    (saddleSourceCenteredMinusIntegrand ε ℓ u
                      (saddleSourceStationaryLogRadius ε ℓ u) T -
                        saddleSourceGaussianMinusIntegrand ε ℓ u T)‖ <
                  κ * ‖minusPolynomial ε (Complex.I * (u : ℂ))‖ *
                    (∫ T : ℝ, saddleSourceGaussianKernel ε ℓ u T)) := by sorry
