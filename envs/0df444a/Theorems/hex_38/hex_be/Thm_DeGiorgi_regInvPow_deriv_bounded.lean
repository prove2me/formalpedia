-- Prove2me | Theorems.hex_38.hex_be.Thm_DeGiorgi_regInvPow_deriv_bounded
-- name    : DeGiorgi.regInvPow_deriv_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:08:27.310804+00:00
-- url     : https://prove2.me/theorems/38be4f33-f108-52e5-a7a1-d2a9aaaec95a
-- title:
--   De Giorgi: reg Inv Pow deriv bounded
-- statement:
--   The De Giorgi construction uses the reg Inv Pow deriv bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L372-L427
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L372-L427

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

theorem DeGiorgi.regInvPow_deriv_bounded {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ M : ℝ, ∀ t, |deriv (regInvPow ε p) t| ≤ M := by sorry
