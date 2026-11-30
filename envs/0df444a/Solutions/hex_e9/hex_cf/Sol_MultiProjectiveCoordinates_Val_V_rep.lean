-- Prove2me | solution 1 for MultiProjectiveCoordinates.Val.V.rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:50:36.19363+00:00
-- url     : https://prove2.me/submissions/640723d7-23a7-4232-bfd4-3e9eb1f33e52

import Mathlib
import Definitions.hex_4e.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SectionInputs
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_30.hex_54.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_MhbNeg
import Theorems.hex_c3.hex_b4.Thm_MultiProjectiveCoordinates_Val_mhb_mul
import Theorems.hex_37.hex_19.Thm_MultiProjectiveCoordinates_Val_mhb_add
import Theorems.hex_b6.hex_b9.Thm_MultiProjectiveCoordinates_Val_mhb_neg
import Theorems.hex_d1.hex_0b.Thm_MultiProjectiveCoordinates_Val_mem_iff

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
theorem _root_.solution (hz : ∀ f ∈ mCoordIdeal y, aeval z f = 0) {s : Ω} {w : 𝕜} (hv : V y z s w) {d : K → ℕ}
    {g h : MRing ι} (hg : IsMultiHomog g d) (hh : IsMultiHomog h d) (e : aeval y g = s * aeval y h) :
    aeval z g = w * aeval z h := by
  obtain ⟨d', g', h', hg', hh', e', n', f'⟩ := hv
  have h1 : IsMultiHomog (g * h' + -(h * g')) (d + d') := mhb_add (mhb_mul hg hh') (mhb_neg (mhb_mul hh hg'))
  have h2 := hz _ ((mem_iff y h1).2 (by simp only [map_add, map_neg, map_mul, e, e']; ring))
  simp only [map_add, map_neg, map_mul, f'] at h2
  apply mul_right_cancel₀ n'
  linear_combination h2
end V
end MultiProjectiveCoordinates.Val
