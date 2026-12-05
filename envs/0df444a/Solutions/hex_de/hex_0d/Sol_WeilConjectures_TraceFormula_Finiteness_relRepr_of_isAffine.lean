-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.relRepr_of_isAffine
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:53:08.233103+00:00
-- url     : https://prove2.me/submissions/e683e3f9-a19c-410a-ba9c-03bb2f71d606

import Mathlib
import Definitions.hex_de.hex_d5.Def_WeilConjectures_TraceFormula_FinitenessCoverRelHeavy
import Theorems.hex_10.hex_0f.Thm_WeilConjectures_TraceFormula_Finiteness_exists_faithfullyFlat_frame
import Theorems.hex_3a.hex_7d.Thm_WeilConjectures_TraceFormula_Finiteness_exists_frame_descG
import Theorems.hex_38.hex_be.Thm_WeilConjectures_TraceFormula_Finiteness_frame_injective
import Theorems.hex_a9.hex_20.Thm_WeilConjectures_TraceFormula_Finiteness_frame_surjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.relRepr_of_isAffine`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}}

variable (L : SmallEtaleAbelianSheaf X) {M₀ : Type u} [AddCommGroup M₀] [Finite M₀]

/-- Frames over an affine étale object are representable -/
theorem _root_.solution (U : X.Etale) [IsAffine U.left] (hL : LocFramedOver L M₀ U) :
    Nonempty (RelRepr L M₀ U) := by
  classical
  have : Fintype (AddAut M₀) := Fintype.ofFinite _
  let j := U.hom
  let L' := Lr j L
  let θ := U.left.isoSpec
  obtain ⟨S, _, _, _, _, x, hx⟩ := exists_faithfullyFlat_frame (L := L') θ (locFramed_restr L hL)
  obtain ⟨z, hz, hzp⟩ := exists_frame_descG (θ := θ) hx
  let P' := obj θ (Cf hx)
  let P : X.Etale := (etaleMap j).obj P'
  let π : P ⟶ U := MorphismProperty.Over.homMk P'.hom rfl trivial

  let Wl := fun {W : X.Etale} (w : W ⟶ U) ↦ liftObj j (toTopU w)
  let eW := fun {W : X.Etale} (w : W ⟶ U) ↦ liftIso j (toTopU w)
  have hfin : IsFinite π.left := by
    have : Module.Finite _ (Cf hx) := finite_descG _
    have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap Γ(U.left, ⊤) (Cf hx)))) :=
      (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
    change IsFinite (Spec.map _ ≫ θ.inv)
    infer_instance

  let tl := fun {W : X.Etale} (w : W ⟶ U) (t : W ⟶ P) (ht : t ≫ π = w) ↦
    (MorphismProperty.Over.homMk t.left (by
      change t.left ≫ P'.hom = w.left ≫ 𝟙 _
      rw [Category.comp_id]
      exact congrArg (fun k ↦ k.left) ht) trivial : Wl w ⟶ P')
  have htl : ∀ {W : X.Etale} (w : W ⟶ U) (t : W ⟶ P) (ht : t ≫ π = w),
      (etaleMap j).map (tl w t ht) = (eW w).hom ≫ t := fun w t ht ↦
    MorphismProperty.Over.Hom.ext (by
      change t.left = 𝟙 _ ≫ t.left
      rw [Category.id_comp])
  refine ⟨⟨P, π, z, (isFrame_restr_iff j L z).1 hz, ?_, ?_, hfin⟩⟩
  · intro W t₁ t₂ hπ hzt
    have h' := frame_injective hx hzp (tl _ t₁ rfl) (tl _ t₂ hπ.symm) (by
      rw [frRes_restr, frRes_restr, htl _ t₁ rfl, htl _ t₂ hπ.symm, ← frRes_frRes, ← frRes_frRes, hzt])
    apply MorphismProperty.Over.Hom.ext
    exact congrArg (fun k ↦ k.left) h'
  · intro W w f hf
    have hf' : IsFrame (L := L') (frRes f (eW w).hom) :=
      (isFrame_restr_iff j L _).2 (hf.restrict _)
    obtain ⟨t', ht'⟩ := frame_surjective hx hzp _ hf'
    refine ⟨(eW w).inv ≫ (etaleMap j).map t', ?_, ?_⟩
    · apply MorphismProperty.Over.Hom.ext
      change 𝟙 _ ≫ t'.left ≫ P'.hom = w.left
      rw [Category.id_comp]
      have := MorphismProperty.Over.w t'
      change t'.left ≫ P'.hom = w.left ≫ 𝟙 _ at this
      rw [this, Category.comp_id]
    · rw [← frRes_frRes, ← frRes_restr, ht', frRes_frRes, Iso.inv_hom_id, frRes_id]

end WeilConjectures.TraceFormula.Finiteness
end

end
