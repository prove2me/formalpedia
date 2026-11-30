-- Prove2me | solution 1 for MultiProjectiveCoordinates.Val.V.int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:37:59.538345+00:00
-- url     : https://prove2.me/submissions/40bb56c5-8ec1-4b84-b49f-1b8987900fb6

import Mathlib
import Definitions.hex_4e.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SectionInputs
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_30.hex_54.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_MhbNeg
import Theorems.hex_e2.hex_f5.Thm_MultiProjectiveCoordinates_Val_mhb_C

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
omit [Fintype K]
namespace MultiProjectiveCoordinates.Val
namespace V
theorem _root_.solution (n : ℤ) : V y z (n : Ω) (n : 𝕜) :=
  ⟨0, C n, C 1, mhb_C _, mhb_C _, by simp, by simp, by simp⟩
end V
end MultiProjectiveCoordinates.Val
