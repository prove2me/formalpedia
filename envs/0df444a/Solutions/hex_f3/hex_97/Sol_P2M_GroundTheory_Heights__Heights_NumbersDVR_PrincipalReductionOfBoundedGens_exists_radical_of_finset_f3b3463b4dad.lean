-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_exists_radical_of_finset_f3b3463b4dad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:28:30.72105+00:00
-- url     : https://prove2.me/submissions/9caf2429-5818-40d6-b578-ebf3d5f76205

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens
import Theorems.hex_e6.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_exists_common_radical_73de6326e1f0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
universe u
open Polynomial IsLocalRing
open GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
variable {A : Type u} [CommRing A] [IsLocalRing A] {I : Ideal A}
variable [IsNoetherianRing A]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
theorem _root_.solution {e : ℕ} (he : ∀ n : ℕ, (I ^ n).spanFinrank ≤ e) (s : Finset A)
    (hs : ∀ x ∈ s, x ∈ I) :
    ∃ m, 1 ≤ m ∧ ∃ c ∈ I ^ m, ∀ x ∈ s, cls I 1 x ∈ (Ideal.span {cls I m c}).radical := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, 0, Ideal.zero_mem _, by simp⟩
  | insert x s hx ih =>
    obtain ⟨m, hm, c, hc, hall⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    obtain ⟨m', hm', c', hc', h1, h2⟩ := exists_common_radical he hm le_rfl hc
      (show x ∈ I ^ 1 by rw [pow_one]; exact hs x (Finset.mem_insert_self x s))
    refine ⟨m', hm', c', hc', fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact h2
    · exact Ideal.radical_le_radical_iff.2 ((Ideal.span_singleton_le_iff_mem _).2 h1) (hall y hy)
end GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
