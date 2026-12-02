-- Prove2me | Theorems.hex_30.hex_a4.Thm_DeGiorgi_SmoothApproximationInternal_sphereOneBlend_fderiv_bound
-- name    : DeGiorgi.SmoothApproximationInternal.sphereOneBlend_fderiv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:13:29.696362+00:00
-- url     : https://prove2.me/theorems/30a44ba4-9a50-5acb-9cb5-e7bab5301488
-- title:
--   Smooth Approximation Internal: sphere One Blend fderiv bound
-- statement:
--   The Smooth Approximation Internal construction uses the sphere One Blend fderiv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L138-L153
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L138-L153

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

theorem DeGiorgi.SmoothApproximationInternal.sphereOneBlend_fderiv_bound {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖fderiv ℝ (sphereOneBlend (d := d) ε) x‖ ≤ ↑Mst * (ε + ε)⁻¹ := by sorry
