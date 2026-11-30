-- Prove2me | solution 1 for MultiProjectiveCoordinates.Val.exists_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:38:07.909891+00:00
-- url     : https://prove2.me/submissions/d73c86af-54ff-459f-9c23-815c597af071

import Mathlib
import Definitions.hex_4e.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SectionInputs
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_30.hex_54.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_MhbNeg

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
theorem _root_.solution (F : Type) [Field F] [NumberField F] :
    ∃ ω : F, IsIntegral ℤ ω ∧ Algebra.adjoin ℚ {ω} = ⊤ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have ha : IsAlgebraic ℚ α := Algebra.IsAlgebraic.isAlgebraic α
  have h1 : Algebra.adjoin ℚ {α} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha, hα]
    rfl
  obtain ⟨n, hn, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 ha).exists_integral_multiple
  refine ⟨n • α, hi, ?_⟩
  rw [eq_top_iff, ← h1, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
  have e : α = ((n : ℚ)⁻¹) • (n • α) := by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn), one_smul]
  have := Subalgebra.smul_mem (Algebra.adjoin ℚ {n • α}) (Algebra.subset_adjoin (Set.mem_singleton _)) ((n : ℚ)⁻¹)
  rw [← e] at this
  exact this
end MultiProjectiveCoordinates.Val
