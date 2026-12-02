-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.orthCount_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:20:27.11385+00:00
-- url     : https://prove2.me/submissions/c8dd92e0-b390-4dad-9f2f-0d1b2bdc8523

import Definitions.hex_86.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiAddLeft
import Definitions.hex_07.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthCountOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset
open Classical
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (h : GoodLeSmall) : OrthCount := by
  intro p _ σ B L W D hW hLW hsm hadd hsym m f hfL hli hspan horth
  have hgood := h p σ B L W D hW hLW hsm hadd hsym m f hfL hli hspan horth
  have hrank : Module.finrank ℤ_[p] L = m := by
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  set S := Finset.univ.filter
    (fun a : Fin m => B (f a) (f a) ≠ 0 ∧ (B (f a) (f a)).valuation ≤ D) with hS
  refine ⟨S.card, fun a => f (S.orderEmbOfFin rfl a), fun a => hfL _,
    hli.comp _ (S.orderEmbOfFin rfl).injective, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact horth _ _ (fun h' => hab ((S.orderEmbOfFin rfl).injective h'))
  · intro a
    have hmem := S.orderEmbOfFin_mem rfl a
    exact (Finset.mem_filter.mp hmem).2
  · rw [hrank]
    exact (Finset.card_le_univ S).trans (le_of_eq (Fintype.card_fin m))
  · unfold Formalism.GM.M.bad
    rw [hrank]
    omega
end Formalism.MainNotions.G.SymmetricFormBlocks
