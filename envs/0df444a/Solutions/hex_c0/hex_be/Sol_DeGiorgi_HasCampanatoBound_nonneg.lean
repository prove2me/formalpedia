-- Prove2me | solution 1 for DeGiorgi.HasCampanatoBound.nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:28:08.388155+00:00
-- url     : https://prove2.me/submissions/4e485be4-ccc5-4279-9ee2-aac633216f23

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
import Theorems.hex_f7.hex_34.Thm_DeGiorgi_campanatoBallValue_nonneg
import Theorems.hex_b7.hex_36.Thm_DeGiorgi_HasCampanatoBound_ballValue_le

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
namespace HasCampanatoBound
theorem _root_.solution
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (_hα : 0 < α) (hR : 0 < R) (hcamp : HasCampanatoBound u x₀ R α C) :
    0 ≤ C := by
  let b : CampanatoBall x₀ R := ⟨(x₀, R), ⟨hR, le_rfl, Set.Subset.rfl⟩⟩
  exact (campanatoBallValue_nonneg b).trans (hcamp.ballValue_le b)
end HasCampanatoBound
end DeGiorgi
