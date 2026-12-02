-- Prove2me | Theorems.hex_0b.hex_0a.Thm_DeGiorgi_SmoothApproximationInternal_fderiv_unitBallExtension_eq_shellFormula_of_mem_outerShell
-- name    : DeGiorgi.SmoothApproximationInternal.fderiv_unitBallExtension_eq_shellFormula_of_mem_outerShell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:14:03.320188+00:00
-- url     : https://prove2.me/theorems/0b0a3bb6-e768-59d4-b205-0e734b5b0742
-- title:
--   Smooth Approximation Internal: fderiv unit Ball Extension eq shell Formula of mem outer Shell
-- statement:
--   The Smooth Approximation Internal construction uses the fderiv unit Ball Extension eq shell Formula of mem outer Shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L341-L347
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L341-L347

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

theorem DeGiorgi.SmoothApproximationInternal.fderiv_unitBallExtension_eq_shellFormula_of_mem_outerShell
    {ψ : E → ℝ} {x : E} (hx : x ∈ unitBallOuterShell (d := d)) :
    fderiv ℝ (unitBallExtension (d := d) ψ) x =
      fderiv ℝ (unitBallShellFormula (d := d) ψ) x := by sorry
