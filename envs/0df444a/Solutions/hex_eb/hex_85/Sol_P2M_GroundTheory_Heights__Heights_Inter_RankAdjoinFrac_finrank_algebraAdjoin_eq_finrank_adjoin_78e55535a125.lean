-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_RankAdjoinFrac_finrank_algebraAdjoin_eq_finrank_adjoin_78e55535a125
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T04:14:37.545801+00:00
-- url     : https://prove2.me/submissions/473414e6-616e-4280-98e0-6c346c411a91

import Mathlib
import Definitions.hex_52.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StRankAdjoinFrac
import Definitions.hex_7f.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRankAdjoinFrac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open Module IntermediateField IntermediateField.algebraAdjoinAdjoin
open GroundTheory.Heights₂.Heights.Inter.RankAdjoinFrac
namespace GroundTheory.Heights₂.Heights.Inter.RankAdjoinFrac
theorem _root_.solution {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (T : Set Ω) :
    finrank K (Algebra.adjoin K T) = finrank K (IntermediateField.adjoin K T) := by
  by_cases hT : ∀ x ∈ T, IsAlgebraic K x
  · rw [← IntermediateField.finrank_eq_finrank_subalgebra, adjoin_toSubalgebra_of_isAlgebraic hT]
  · push Not at hT
    obtain ⟨x, hx, hnx⟩ := hT
    have h1 : finrank K (Algebra.adjoin K T) = 0 := by
      by_contra h0
      have := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h0)
      exact hnx ((Algebra.IsAlgebraic.isAlgebraic
        (⟨x, Algebra.subset_adjoin hx⟩ : Algebra.adjoin K T)).algHom (Algebra.adjoin K T).val)
    have h2 : finrank K (IntermediateField.adjoin K T) = 0 := by
      by_contra h0
      have := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h0)
      exact hnx ((Algebra.IsAlgebraic.isAlgebraic
        (⟨x, subset_adjoin K T hx⟩ : IntermediateField.adjoin K T)).algHom (IntermediateField.adjoin K T).val)
    rw [h1, h2]
end GroundTheory.Heights₂.Heights.Inter.RankAdjoinFrac
