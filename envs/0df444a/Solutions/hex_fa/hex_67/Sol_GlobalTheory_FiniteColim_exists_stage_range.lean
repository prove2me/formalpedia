-- Prove2me | solution 1 for GlobalTheory.FiniteColim.exists_stage_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:52:44.499647+00:00
-- url     : https://prove2.me/submissions/971cff46-4d73-4f12-8c02-22f524976810

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimit
import Theorems.hex_9c.hex_34.Thm_GlobalTheory_TorsorColim_bcAct_tmul
import Theorems.hex_1b.hex_d3.Thm_GlobalTheory_TorsorColim_prodMapOf_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsorColim.bcAct_tmul
attribute [local simp] GlobalTheory.TorsorColim.prodMapOf_tmul



set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FiniteColim
open MvPolynomial
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
namespace GlobalTheory.FiniteColim
theorem _root_.solution {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ CommRingCat.{0}}
    {c : Cocone F} (hc : IsColimit c) (j : J) (s : Finset c.pt) :
    ∃ (k : J) (_ : j ⟶ k), ∀ x ∈ s, x ∈ Set.range (c.ι.app k).hom := by
  classical
  have hc' := isColimitOfPreserves (forget _) hc
  choose jx x hx using fun y : c.pt ↦ Types.jointly_surjective_of_isColimit hc' y
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (insert j (s.image jx))
  obtain ⟨f⟩ := hk (Finset.mem_insert_self _ _)
  refine ⟨k, f, fun y hy => ?_⟩
  obtain ⟨g⟩ := hk (Finset.mem_insert_of_mem (Finset.mem_image_of_mem jx hy))
  refine ⟨F.map g (x y), ?_⟩
  have h1 := hx y
  have h2 := congr(($(c.w g)).hom (x y))
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  rw [h2]
  exact h1
end GlobalTheory.FiniteColim
