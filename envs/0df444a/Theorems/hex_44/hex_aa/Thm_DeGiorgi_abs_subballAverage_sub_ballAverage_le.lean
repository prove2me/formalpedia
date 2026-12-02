-- Prove2me | Theorems.hex_44.hex_aa.Thm_DeGiorgi_abs_subballAverage_sub_ballAverage_le
-- name    : DeGiorgi.abs_subballAverage_sub_ballAverage_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:15:12.805558+00:00
-- url     : https://prove2.me/theorems/44aa6e5c-9c9d-59fe-87e7-00b2cea056bd
-- title:
--   De Giorgi: abs subball Average sub ball Average le
-- statement:
--   The average on a sub-ball differs from the average on a larger ball by at most
--   the volume ratio times the mean oscillation on the larger ball.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L282-L355
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L282-L355

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_29.hex_8d.Def_DeGiorgi_Oscillation_LocalJohnNirenberg
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.abs_subballAverage_sub_ballAverage_le
    {u : E → ℝ} {x c : E} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hsub : Metric.ball c s ⊆ Metric.ball x r)
    (hu_int : IntegrableOn u (Metric.ball x r) volume) :
    |⨍ z in Metric.ball c s, u z ∂volume - ⨍ z in Metric.ball x r, u z ∂volume| ≤
      (r / s) ^ d * (⨍ z in Metric.ball x r, ‖u z - ⨍ w in Metric.ball x r, u w ∂volume‖ ∂volume) := by sorry
