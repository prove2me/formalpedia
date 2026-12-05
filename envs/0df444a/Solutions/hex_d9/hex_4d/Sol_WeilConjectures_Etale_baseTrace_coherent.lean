-- Prove2me | solution 1 for WeilConjectures.Etale.baseTrace_coherent
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:30:02.608466+00:00
-- url     : https://prove2.me/submissions/6a32bb8b-208f-4aa4-9fb1-283d016795cd

import Mathlib
import Definitions.hex_ee.hex_2f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionSection
import Theorems.hex_ee.hex_43.Thm_WeilConjectures_Etale_genArrow_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.baseTrace_coherent`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

variable {U : Scheme.{0}} {𝒞 : Type*} [Category 𝒞] (H : SmallEtaleAbelianSheaf U ⥤ 𝒞) (N : ℕ) {A : 𝒞}
  (B : ∀ ⦃W : Scheme.{0}⦄, (W ⟶ U) → Prop)
  (T : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι], B ι →
    (H.obj (genSheaf (Scheme.Etale.mk ι) N) ⟶ A))

private theorem bk_transport {W : Scheme.{0}} {Q : U.Etale} (φ ψ : W ⟶ U) (e : φ = ψ) [IsOpenImmersion φ]
    [IsOpenImmersion ψ] (hφ : B φ) (hψ : B ψ) (h : Q ⟶ Scheme.Etale.mk φ) (h' : Q ⟶ Scheme.Etale.mk ψ)
    (hl : h.left = h'.left) :
    H.map (genArrow h N) ≫ T φ hφ = H.map (genArrow h' N) ≫ T ψ hψ := by
  subst e
  have : h = h' := MorphismProperty.Over.Hom.ext hl
  subst this
  rfl

private theorem bk_factor {W W₀ : Scheme.{0}} {Q : U.Etale} (ι : W ⟶ U) [IsOpenImmersion ι] (b : W₀ ⟶ W)
    [IsOpenImmersion b] (f : Q ⟶ Scheme.Etale.mk ι) (h : Q ⟶ Scheme.Etale.mk (b ≫ ι))
    (hl : h.left ≫ b = f.left) :
    f = h ≫ genTransitionSiteArrow ι b := by
  apply MorphismProperty.Over.Hom.ext
  exact hl.symm

/-- Coherence of base traces over two members of the covering class -/
theorem _root_.solution
    (hBs : ∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ U) (b : W' ⟶ W) [IsOpenImmersion ι] [IsOpenImmersion b],
      B ι → B (b ≫ ι))
    (hT : ∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : B ι) (b : W' ⟶ W) [IsOpenImmersion b],
      H.map (genArrow (genTransitionSiteArrow ι b) N) ≫ T ι hι = T (b ≫ ι) (hBs ι b hι))
    (Q : U.Etale) {W₁ W₂ : Scheme.{0}} (ι₁ : W₁ ⟶ U) [IsOpenImmersion ι₁] (h₁ : B ι₁)
    (ι₂ : W₂ ⟶ U) [IsOpenImmersion ι₂] (h₂ : B ι₂)
    (f : Q ⟶ Scheme.Etale.mk ι₁) (g : Q ⟶ Scheme.Etale.mk ι₂) :
    H.map (genArrow f N) ≫ T ι₁ h₁ = H.map (genArrow g N) ≫ T ι₂ h₂ := by
  have hf : f.left ≫ ι₁ = Q.hom := by
    have h := f.w
    simp only [Functor.id_map, Functor.const_obj_obj, Functor.id_obj] at h
    exact h.trans (Category.comp_id _)
  have hg : g.left ≫ ι₂ = Q.hom := by
    have h := g.w
    simp only [Functor.id_map, Functor.const_obj_obj, Functor.id_obj] at h
    exact h.trans (Category.comp_id _)
  let l : Q.left ⟶ pullback ι₁ ι₂ := pullback.lift f.left g.left (hf.trans hg.symm)
  let h : Q ⟶ Scheme.Etale.mk (pullback.fst ι₁ ι₂ ≫ ι₁) :=
    MorphismProperty.Over.homMk l (by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ι₁) (pullback.lift_fst f.left g.left (hf.trans hg.symm))).trans hf)) trivial
  let h' : Q ⟶ Scheme.Etale.mk (pullback.snd ι₁ ι₂ ≫ ι₂) :=
    MorphismProperty.Over.homMk l (by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ι₂) (pullback.lift_snd f.left g.left (hf.trans hg.symm))).trans hg)) trivial
  rw [bk_factor ι₁ (pullback.fst ι₁ ι₂) f h (pullback.lift_fst _ _ _),
    bk_factor ι₂ (pullback.snd ι₁ ι₂) g h' (pullback.lift_snd _ _ _),
    genArrow_comp, genArrow_comp, H.map_comp, H.map_comp, Category.assoc, Category.assoc, hT, hT]
  exact bk_transport H N B T _ _ pullback.condition _ _ h h' rfl

end WeilConjectures.Etale
end

end
