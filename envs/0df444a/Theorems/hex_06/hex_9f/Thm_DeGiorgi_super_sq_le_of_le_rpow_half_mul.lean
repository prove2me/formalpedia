-- Prove2me | Theorems.hex_06.hex_9f.Thm_DeGiorgi_super_sq_le_of_le_rpow_half_mul
-- name    : DeGiorgi.super_sq_le_of_le_rpow_half_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:07:54.102346+00:00
-- url     : https://prove2.me/theorems/069f6f0d-95f2-5a04-b193-433e0b5635fd
-- title:
--   De Giorgi: super sq le of le rpow half mul
-- statement:
--   Squaring a bound of the form `c ≤ a^(1/2) * b^(1/2)` gives `c² ≤ a * b`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L2018-L2039
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L2018-L2039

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

theorem DeGiorgi.super_sq_le_of_le_rpow_half_mul {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : c ≤ a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2)) :
    c ^ (2 : ℕ) ≤ a * b := by sorry
