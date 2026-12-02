-- Prove2me | solution 1 for DeGiorgi.campanatoBallValue_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:21.113963+00:00
-- url     : https://prove2.me/submissions/7c8d7e52-1128-425c-a15e-e1a8349e3798

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {α : ℝ} {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) :
    0 ≤ campanatoBallValue u α b := by
  rcases b with ⟨⟨x, r⟩, ⟨hr, hrR, hsub⟩⟩
  unfold campanatoBallValue
  have hAvg_nonneg :
      0 ≤ ⨍ y in Metric.ball x r,
          |u y - ⨍ z in Metric.ball x r, u z| ∂volume := by
    rw [MeasureTheory.setAverage_eq]
    refine mul_nonneg ?_ ?_
    · positivity
    · exact MeasureTheory.setIntegral_nonneg measurableSet_ball fun y hy ↦ abs_nonneg _
  exact mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _) hAvg_nonneg
end DeGiorgi
