-- Prove2me | Theorems.hex_00.hex_8f.Thm_DeGiorgi_superExactFwd_power_deriv_sq
-- name    : DeGiorgi.superExactFwd_power_deriv_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:09:18.55142+00:00
-- url     : https://prove2.me/theorems/008f74f0-7cc1-5309-b3c2-2782e4f4d57a
-- title:
--   De Giorgi: super Exact Fwd power deriv sq
-- statement:
--   The De Giorgi construction uses the super Exact Fwd power deriv sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1315-L1350
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1315-L1350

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

theorem DeGiorgi.superExactFwd_power_deriv_sq
    {ε p t : ℝ} (hε : 0 < ε) (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) :
    (deriv (superExactShiftReg ε (p / 2)) t) ^ 2 =
      (p ^ 2 / (4 * (1 - p))) *
        (-(deriv (superExactShiftReg ε (p - 1)) t)) := by sorry
