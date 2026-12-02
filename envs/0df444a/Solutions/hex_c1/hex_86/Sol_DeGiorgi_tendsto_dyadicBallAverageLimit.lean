-- Prove2me | solution 1 for DeGiorgi.tendsto_dyadicBallAverageLimit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:30:33.533378+00:00
-- url     : https://prove2.me/submissions/70e8eb34-1f4e-4430-bc94-ec0139c02c11

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
import Theorems.hex_82.hex_68.Thm_DeGiorgi_dyadicBallAverage_cauchy

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x₀ x : E} {R α C ρ : ℝ}
    (hα : 0 < α)
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R) :
    Tendsto (dyadicBallAverage u x ρ) atTop (𝓝 (dyadicBallAverageLimit u x ρ)) := by
  simpa [dyadicBallAverageLimit] using
    (dyadicBallAverage_cauchy hα hcamp hρ hρR hsub).tendsto_limUnder
end DeGiorgi
