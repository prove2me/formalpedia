-- Prove2me | Theorems.hex_01.hex_40.Thm_DeGiorgi_SmoothApproximationInternal_tendsto_fderiv_smoothUnitBallExtensionApprox_pointwise
-- name    : DeGiorgi.SmoothApproximationInternal.tendsto_fderiv_smoothUnitBallExtensionApprox_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:53.559153+00:00
-- url     : https://prove2.me/theorems/0140b5c3-8bb5-40f4-96a5-2906c0f6d2e1
-- title:
--   Smooth Approximation Internal: tendsto fderiv smooth Unit Ball Extension Approx pointwise
-- statement:
--   The Smooth Approximation Internal construction uses the tendsto fderiv smooth Unit Ball Extension Approx pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L295-L383
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L295-L383

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]

theorem DeGiorgi.SmoothApproximationInternal.tendsto_fderiv_smoothUnitBallExtensionApprox_pointwise
    {ψ : E → ℝ} {x : E}
    (hx1 : ‖x‖ ≠ 1) (hx2 : ‖x‖ ≠ 2) :
    Tendsto
      (fun n => fderiv ℝ (smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ) x)
      atTop (nhds (fderiv ℝ (unitBallExtension (d := d) ψ) x)) := by sorry
