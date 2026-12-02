-- Prove2me | Theorems.hex_0f.hex_71.Thm_DeGiorgi_SmoothApproximationInternal_contDiffAt_unitBallShellFormula
-- name    : DeGiorgi.SmoothApproximationInternal.contDiffAt_unitBallShellFormula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:13:00.258314+00:00
-- url     : https://prove2.me/theorems/0f716eed-c466-5c74-bf9c-f0e2fac36b55
-- title:
--   Smooth Approximation Internal: cont Diff At unit Ball Shell Formula
-- statement:
--   The Smooth Approximation Internal construction uses the cont Diff At unit Ball Shell Formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L268-L278
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L268-L278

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

theorem DeGiorgi.SmoothApproximationInternal.contDiffAt_unitBallShellFormula
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {x : E} (hx0 : x ≠ (0 : E)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (unitBallShellFormula (d := d) ψ) x := by sorry
