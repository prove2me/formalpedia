-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.packet_bound_of_volume_kernel_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:40.002548+00:00
-- url     : https://prove2.me/submissions/765aeec3-f5ba-47d3-8398-2a769008abce

import Definitions.hex_8c.hex_36.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionCountCuspOfTrivialIdempotent
import Definitions.hex_66.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ArchimedeanRestrictionStronglyContinuous
import Definitions.hex_84.hex_4c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RegularRepAlgebraicMeasurableContinuous
import Theorems.hex_36.hex_24.Thm_Formalism_MainNotions_BridgeLemma_third_part_of_final_estimates
import Theorems.hex_b0.hex_ce.Thm_Formalism_MainNotions_LeviCoordinates_kernel_conditions_iff_without_regular_rep
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (cε C₁ c₁ A A₂ : ℝ) (hcε : 0 < cε) (hcε2 : cε ≤ 1 / 2) (hC₁ : 1 ≤ C₁) (hc₁ : 0 < c₁)
    (hA : 1 ≤ A) (hA₂ : 0 ≤ A₂) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ n₁ : ℕ, ∀ Cb : ℝ, ∃ C₂ : ℝ, ∀ (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (C cb : ℝ),
      n₁ ≤ n₀ → C₂ ≤ C → adm2 D → DiscreteSeriesDecayBound D → Conclusion2 D n₀ A Cb → KernelDiagonalVolumeModulusConditions n₀ A C cb c₁ A₂ cε C₁ →
      PointsLemma D n₀ A C c' cb := by
  obtain ⟨c', hc', n₁, h⟩ := third_part_of_final_estimates cε C₁ c₁ A A₂ hcε hcε2 hC₁ hc₁ hA hA₂
  refine ⟨c', hc', n₁, fun Cb => ?_⟩
  obtain ⟨C₂, h2⟩ := h Cb
  exact ⟨C₂, fun D n₀ C cb a b c d e f => h2 D n₀ C cb a b c d e ((kernel_conditions_iff_without_regular_rep n₀ A C cb c₁ A₂ cε C₁).2 f)⟩
end Formalism.MainNotions.LeviCoordinates
