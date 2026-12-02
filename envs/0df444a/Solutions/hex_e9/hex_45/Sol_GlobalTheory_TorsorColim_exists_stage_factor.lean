-- Prove2me | solution 1 for GlobalTheory.TorsorColim.exists_stage_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:26:40.055518+00:00
-- url     : https://prove2.me/submissions/15f42558-6cf5-41e9-97aa-00e04569bd40

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_7f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsColimitPushoutUnder
import Definitions.hex_7b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZmodActionModelOfIsColimitFiltered

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
open GlobalTheory GlobalTheory.TorsorColim
namespace GlobalTheory.TorsorColim
theorem _root_.solution {K : Type} [SmallCategory K] [IsFiltered K] {I : Type} [Finite I]
    {R S : CommRingCat.{0}} (E : K ⥤ CommRingCat.{0}) (α : (Functor.const _).obj R ⟶ E)
    (φ : R ⟶ S) (c : Cocone E) (hc : IsColimit c) (hφ : φ.hom.FinitePresentation)
    (a : I → (S ⟶ c.pt)) (ha : ∀ i k, φ ≫ a i = α.app k ≫ c.ι.app k) :
    ∃ (m : K) (s : I → (S ⟶ E.obj m)), ∀ i, φ ≫ s i = α.app m ∧ s i ≫ c.ι.app m = a i := by
  classical
  choose l s h₁ h₂ using fun i => RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit R E α φ c
    hc hφ (a i) (ha i)
  letI := Fintype.ofFinite I
  obtain ⟨m, hm⟩ := IsFiltered.sup_objs_exists (Finset.univ.image l)
  have r : ∀ i, l i ⟶ m := fun i => (hm (Finset.mem_image_of_mem l (Finset.mem_univ i))).some
  refine ⟨m, fun i => s i ≫ E.map (r i), fun i => ⟨?_, ?_⟩⟩
  · rw [reassoc_of% (h₁ i), ← α.naturality]
    exact Category.id_comp _
  · rw [Category.assoc, c.w, ← h₂]
end GlobalTheory.TorsorColim
