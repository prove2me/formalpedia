-- Prove2me | solution 1 for GlobalTheory.NB.LT.exists_algEquiv_X_add_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:39:41.679325+00:00
-- url     : https://prove2.me/submissions/23aafa92-2abf-4b41-9d24-417bb70a6ed1

import Mathlib
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_11.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgEquivXAddC
import Theorems.hex_2c.hex_15.Thm_GlobalTheory_NB_LT_exists_algHom_X_add_C
import Theorems.hex_bd.hex_2f.Thm_GlobalTheory_NB_LT_algHom_ext_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.NB.LT
open GlobalTheory GlobalTheory.NB GlobalTheory.NB.LT
namespace GlobalTheory.NB.LT
theorem _root_.solution : ∀ {O : Type} [CommRing O] (I : Ideal O) [IsAdicComplete I O] (c : O), c ∈ I → ∃ lev : O⟦X⟧ ≃ₐ[O] O⟦X⟧, lev X = X + C c := by
  intro O _ I _ c hc
  obtain ⟨s, hs⟩ := exists_algHom_X_add_C I c hc
  obtain ⟨t, ht⟩ := exists_algHom_X_add_C I (-c) (neg_mem hc)
  have hC : ∀ (u : O⟦X⟧ →ₐ[O] O⟦X⟧) (a : O), u (C a) = C a := fun u a => u.commutes a
  have h1 : (s.comp t) X = X := by
    rw [AlgHom.comp_apply, ht, map_add, hs, hC, map_neg]; ring
  have h2 : (t.comp s) X = X := by
    rw [AlgHom.comp_apply, hs, map_add, ht, hC, map_neg]; ring
  exact ⟨AlgEquiv.ofAlgHom s t (algHom_ext_X _ _ h1 (by rw [h1])) (algHom_ext_X _ _ h2 (by rw [h2])), hs⟩
end GlobalTheory.NB.LT
