-- Prove2me | solution 1 for MultiProjectiveCoordinates.Val.V.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:00:40.874209+00:00
-- url     : https://prove2.me/submissions/91a451b3-7bf3-4847-9200-6fdcf58997cf

import Mathlib
import Definitions.hex_4e.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SectionInputs
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_30.hex_54.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_MhbNeg
import Theorems.hex_e9.hex_cf.Thm_MultiProjectiveCoordinates_Val_V_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MultiProjectiveCoordinates MultiProjectiveCoordinates.Val
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Small
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {𝕜 : Type} [Field 𝕜]
variable {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → 𝕜}
namespace MultiProjectiveCoordinates.Val
namespace V
theorem _root_.solution (hz : ∀ f ∈ mCoordIdeal y, aeval z f = 0) {s : Ω} {w w' : 𝕜} (hv : V y z s w)
    (hv' : V y z s w') : w = w' := by
  obtain ⟨d, g, h, hg, hh, e, n, f⟩ := hv'
  exact mul_right_cancel₀ n ((hv.rep hz hg hh e).symm.trans f)
end V
end MultiProjectiveCoordinates.Val
