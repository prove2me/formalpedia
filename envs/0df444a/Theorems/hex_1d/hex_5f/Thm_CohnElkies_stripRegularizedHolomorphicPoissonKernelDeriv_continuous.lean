-- Prove2me | Theorems.hex_1d.hex_5f.Thm_CohnElkies_stripRegularizedHolomorphicPoissonKernelDeriv_continuous
-- name    : CohnElkies.stripRegularizedHolomorphicPoissonKernelDeriv_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:52.291105+00:00
-- url     : https://prove2.me/theorems/1d5ff20e-c864-42c6-84a1-e9ba0a6f2c1a
-- title:
--   CohnElkies.stripRegularizedHolomorphicPoissonKernelDeriv_continuous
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
open scoped Interval Topology

theorem CohnElkies.stripRegularizedHolomorphicPoissonKernelDeriv_continuous
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ) :
    Continuous
      (fun y : ℝ => stripRegularizedHolomorphicPoissonKernelDeriv ℓ z y) := by sorry
