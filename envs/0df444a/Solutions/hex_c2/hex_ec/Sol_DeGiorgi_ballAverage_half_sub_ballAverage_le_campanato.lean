-- Prove2me | solution 1 for DeGiorgi.ballAverage_half_sub_ballAverage_le_campanato
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:33:36.561015+00:00
-- url     : https://prove2.me/submissions/1c4558f1-d3dc-4703-9c4a-c68122113fa0

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
import Theorems.hex_58.hex_e3.Thm_DeGiorgi_hasCampanatoBound_of_ballSubset
import Theorems.hex_d0.hex_74.Thm_DeGiorgi_le_mul_rpow_of_inv_rpow_mul_le
import Theorems.hex_bb.hex_47.Thm_DeGiorgi_abs_ballAverage_half_sub_ballAverage_le

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C)
    {x : E} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hsub : Metric.ball x r ⊆ Metric.ball x₀ R) :
    |⨍ z in Metric.ball x (r / 2), u z ∂volume - ⨍ z in Metric.ball x r, u z ∂volume|
      ≤ (2 : ℝ) ^ d * C * r ^ α := by
  rcases hasCampanatoBound_of_ballSubset hcamp hr hrR hsub with ⟨hu_int, hball⟩
  have hosc :
      ⨍ z in Metric.ball x r,
          |u z - ⨍ w in Metric.ball x r, u w| ∂volume
        ≤ C * r ^ α :=
    le_mul_rpow_of_inv_rpow_mul_le hr hball
  calc
    |⨍ z in Metric.ball x (r / 2), u z ∂volume - ⨍ z in Metric.ball x r, u z ∂volume|
      ≤ (2 : ℝ) ^ d *
          ⨍ z in Metric.ball x r,
            |u z - ⨍ w in Metric.ball x r, u w| ∂volume :=
      abs_ballAverage_half_sub_ballAverage_le hr hu_int
    _ ≤ (2 : ℝ) ^ d * (C * r ^ α) := by
      gcongr
    _ = (2 : ℝ) ^ d * C * r ^ α := by ring
end DeGiorgi
