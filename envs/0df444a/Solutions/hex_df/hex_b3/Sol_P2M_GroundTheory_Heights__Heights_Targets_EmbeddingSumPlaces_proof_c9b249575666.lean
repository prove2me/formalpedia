-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_EmbeddingSumPlaces_proof_c9b249575666
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:09:14.1919+00:00
-- url     : https://prove2.me/submissions/0bc98f23-ea05-45d6-84c4-e949f59429c9

import Mathlib
import Definitions.hex_5f.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsEmbeddingSumPlaces
import Definitions.hex_ed.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PEmbeddingSumPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open NumberField NumberField.InfinitePlace
open scoped Classical
namespace GroundTheory.Heights₂.Heights.Targets
namespace EmbeddingSumPlaces
theorem _root_.solution : EmbeddingSumPlaces.Statement := by
  intro F _ _ g hg
  rw [← Finset.univ.sum_fiberwise (fun σ => InfinitePlace.mk σ)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have h : ∀ σ ∈ ({σ | InfinitePlace.mk σ = w} : Finset (F →+* ℂ)), g σ = g w.embedding := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    subst hσ
    rcases embedding_mk_eq σ with h | h
    · rw [h]
    · rw [h, hg]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  congr 1
  exact_mod_cast card_filter_mk_eq w
end EmbeddingSumPlaces
end GroundTheory.Heights₂.Heights.Targets
