-- Prove2me | Theorems.hex_31.hex_b5.Thm_DeGiorgi_JNBall_closedBall_fivefold_subset_sixBall
-- name    : DeGiorgi.JNBall.closedBall_fivefold_subset_sixBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:15:28.697456+00:00
-- url     : https://prove2.me/theorems/31b513cc-48c0-51ce-94f4-65e88d573d8c
-- title:
--   JNBall: closed Ball fivefold subset six Ball
-- statement:
--   The JNBall construction uses the closed Ball fivefold subset six Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L138-L147
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L138-L147

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_29.hex_8d.Def_DeGiorgi_Oscillation_LocalJohnNirenberg
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.JNBall.closedBall_fivefold_subset_sixBall {x₀ : E} {R : ℝ} (b : JNBall x₀ R) :
    Metric.closedBall b.center (5 * b.radius) ⊆ Metric.ball x₀ (6 * R) := by sorry
