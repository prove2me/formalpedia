-- Prove2me | Theorems.hex_25.hex_16.Thm_DeGiorgi_SmoothApproximationInternal_sphereTwoBlend_fderiv_bound
-- name    : DeGiorgi.SmoothApproximationInternal.sphereTwoBlend_fderiv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:13:32.723389+00:00
-- url     : https://prove2.me/theorems/2516a39d-159d-526e-9727-416fceb647cc
-- title:
--   Smooth Approximation Internal: sphere Two Blend fderiv bound
-- statement:
--   The Smooth Approximation Internal construction uses the sphere Two Blend fderiv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L156-L163
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L156-L163

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]

theorem DeGiorgi.SmoothApproximationInternal.sphereTwoBlend_fderiv_bound {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖fderiv ℝ (sphereTwoBlend (d := d) ε) x‖ ≤ ↑Mst * (ε + ε)⁻¹ := by sorry
