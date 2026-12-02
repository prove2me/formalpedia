-- Prove2me | Theorems.hex_0e.hex_7f.Thm_DeGiorgi_crossover_volumeReal_closedBall_eq
-- name    : DeGiorgi.crossover_volumeReal_closedBall_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:43.352152+00:00
-- url     : https://prove2.me/theorems/0e7f59de-c5f6-5cc1-8d31-1b0f0c841a25
-- title:
--   De Giorgi: crossover volume Real closed Ball eq
-- statement:
--   The De Giorgi construction uses the crossover volume Real closed Ball eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L110-L119
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L110-L119

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)

theorem DeGiorgi.crossover_volumeReal_closedBall_eq
    (x : E) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.closedBall x r) =
      r ^ d * volume.real (Metric.ball (0 : E) 1) := by sorry
