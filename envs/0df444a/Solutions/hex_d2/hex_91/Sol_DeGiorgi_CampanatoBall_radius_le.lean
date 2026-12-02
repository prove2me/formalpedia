-- Prove2me | solution 1 for DeGiorgi.CampanatoBall.radius_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:33:21.046806+00:00
-- url     : https://prove2.me/submissions/71a08b5e-0d5e-490c-be43-d387f96fbdea

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.CampanatoBall
namespace DeGiorgi.CampanatoBall
theorem _root_.solution {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : b.radius ≤ R := b.2.2.1
end DeGiorgi.CampanatoBall
