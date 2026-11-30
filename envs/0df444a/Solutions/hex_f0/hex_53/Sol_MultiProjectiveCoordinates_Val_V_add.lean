-- Prove2me | solution 1 for MultiProjectiveCoordinates.Val.V.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:50:30.973321+00:00
-- url     : https://prove2.me/submissions/c261af56-399f-4389-9ab4-98ca3fb97ad1

import Mathlib
import Definitions.hex_4e.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SectionInputs
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_30.hex_54.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_MhbNeg
import Theorems.hex_c3.hex_b4.Thm_MultiProjectiveCoordinates_Val_mhb_mul
import Theorems.hex_37.hex_19.Thm_MultiProjectiveCoordinates_Val_mhb_add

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
theorem _root_.solution {s t : Ω} {w x : 𝕜} (h1 : V y z s w) (h2 : V y z t x) : V y z (s + t) (w + x) := by
  obtain ⟨d, g, h, hg, hh, e, n, f⟩ := h1
  obtain ⟨d', g', h', hg', hh', e', n', f'⟩ := h2
  refine ⟨d + d', g * h' + h * g', h * h', mhb_add (mhb_mul hg hh') (mhb_mul hh hg'), mhb_mul hh hh', ?_, ?_, ?_⟩
  · simp only [map_add, map_mul, e, e']; ring
  · rw [map_mul]; exact mul_ne_zero n n'
  · simp only [map_add, map_mul, f, f']; ring
end V
end MultiProjectiveCoordinates.Val
