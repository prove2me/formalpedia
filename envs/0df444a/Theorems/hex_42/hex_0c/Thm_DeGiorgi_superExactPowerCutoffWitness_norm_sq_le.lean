-- Prove2me | Theorems.hex_42.hex_0c.Thm_DeGiorgi_superExactPowerCutoffWitness_norm_sq_le
-- name    : DeGiorgi.superExactPowerCutoffWitness_norm_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:10:05.456867+00:00
-- url     : https://prove2.me/theorems/420c016b-9f66-58d1-b539-9ab616faac68
-- title:
--   De Giorgi: super Exact Power Cutoff Witness norm sq le
-- statement:
--   The De Giorgi construction uses the super Exact Power Cutoff Witness norm sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1953-L2015
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1953-L2015

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.superExactPowerCutoffWitness_norm_sq_le
    {u η : E → ℝ} {ε a s Cη : ℝ}
    (hε : 0 < ε) (ha : a < 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s)
    (x : E) :
    ‖(superExactPowerCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (a := a)
      (s := s) (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound hη_sub_ball).weakGrad x‖ ^ 2 ≤
      2 * (η x ^ 2 * (deriv (superExactShiftReg ε a) (u x)) ^ 2 * ‖hu1.weakGrad x‖ ^ 2) +
      2 * (‖fderiv ℝ η x‖ ^ 2 * (superExactShiftPow ε a (u x)) ^ 2) := by sorry
