-- Prove2me | Theorems.hex_30.hex_15.Thm_P2M_DeGiorgi_crossoverC__pos_c97431b9ff04
-- name    : P2M_DeGiorgi_crossoverC__pos_c97431b9ff04
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:09.635907+00:00
-- url     : https://prove2.me/theorems/3015ab90-0c6e-556b-8f27-f6d20d8007fe
-- title:
--   P2 M De Giorgi crossover C  pos c97431b9ff04: P2 M De Giorgi crossover C  pos c97431b9ff04
-- statement:
--   The P2 M De Giorgi crossover C  pos c97431b9ff04 construction uses the P2 M De Giorgi crossover C  pos c97431b9ff04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L703-L711
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L703-L711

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

theorem P2M_DeGiorgi_crossoverC__pos_c97431b9ff04 : 0 < c_crossover' d := by sorry

alias «DeGiorgi».«crossoverC'_pos» := P2M_DeGiorgi_crossoverC__pos_c97431b9ff04
