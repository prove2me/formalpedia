-- Prove2me | solution 1 for DeGiorgi.CampanatoBall.radius_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:33:11.932541+00:00
-- url     : https://prove2.me/submissions/07a7d6b1-020e-4e04-84d3-06d84e066994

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
theorem _root_.solution {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : 0 < b.radius := b.2.1
end DeGiorgi.CampanatoBall
