-- Prove2me | solution 1 for WeilConjectures.Etale.exists_lerayModelTower_corners
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:23:37.951101+00:00
-- url     : https://prove2.me/submissions/95a83a5c-6b19-435b-81bf-ec22f3882c02

import Mathlib
import Definitions.hex_28.hex_c5.Def_WeilConjectures_Etale_LerayModelTower_RecOn

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_lerayModelTower_corners`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Glue (locallyProjective_comp_closed locallyProjective_pullback_fst)

namespace WeilConjectures.Etale

private lemma lp_snd_of_isPullback {K : Type} [Field K] {P X Y Z : Scheme.{0}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (H : IsPullback fst snd f g) (w : Z ⟶ Spec (.of K))
    [LocallyOfFiniteType (g ≫ w)] (hf : LocallyProjective K f) : LocallyProjective K snd := by
  have h₁ := locallyProjective_pullback_fst g f w hf
  have h₂ := locallyProjective_comp_closed (H.isoPullback.hom ≫ (pullbackSymmetry f g).hom) h₁
  simpa only [Category.assoc, pullbackSymmetry_hom_comp_fst, IsPullback.isoPullback_hom_snd] using h₂

/-- The corners of a model tower -/
theorem _root_.solution {K : Type} [Field K] {X Y₁ Y₂ S P M₃ : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) (p : P ⟶ S) (i₃ : Y₂ ⟶ M₃) [IsOpenImmersion i₃] (r₃ : M₃ ⟶ S)
    [LocallyOfFiniteType (r₃ ≫ w)] (f₁ : X ⟶ Y₁) (f₂ : Y₁ ⟶ Y₂)
    (Tw : LerayModelTower w j p i₃ r₃ f₁ f₂) :
    ∃ (A₁ A₂ A₁₂ : Scheme.{0}) (v₁ : X ⟶ A₁) (s₁ : A₁ ⟶ Y₁) (v₂ : Y₁ ⟶ A₂) (s₂ : A₂ ⟶ Y₂)
      (v₁₂ : X ⟶ A₁₂) (s₁₂ : A₁₂ ⟶ Y₂) (t₂ : A₂ ⟶ Tw.T₂) (t₁₂ : A₁₂ ⟶ Tw.G₁.T) (τ : A₁ ⟶ A₁₂)
      (π : A₁₂ ⟶ A₂),
      IsOpenImmersion v₁ ∧ IsProper s₁ ∧ IsOpenImmersion v₂ ∧ IsProper s₂ ∧ IsOpenImmersion v₁₂ ∧
      IsProper s₁₂ ∧ LocallyProjective K s₁ ∧ LocallyProjective K s₂ ∧ LocallyProjective K s₁₂ ∧
      IsOpenImmersion t₂ ∧ IsOpenImmersion t₁₂ ∧ IsOpenImmersion τ ∧ IsProper π ∧ LocallyProjective K π ∧
      IsPullback t₂ s₂ Tw.b₂ i₃ ∧ IsPullback t₁₂ π Tw.G₁.b t₂ ∧ IsPullback τ s₁ π v₂ ∧
      IsPullback t₁₂ s₁₂ (Tw.G₁.b ≫ Tw.b₂) i₃ ∧ IsPullback (τ ≫ t₁₂) s₁ Tw.G₁.b Tw.u₂ ∧
      v₁ ≫ s₁ = f₁ ∧ v₂ ≫ s₂ = f₂ ∧ v₁₂ ≫ s₁₂ = f₁ ≫ f₂ ∧ π ≫ s₂ = s₁₂ ∧ v₂ ≫ t₂ = Tw.u₂ ∧
      v₁ ≫ τ ≫ t₁₂ = Tw.G₁.u ∧ v₁ ≫ τ = v₁₂ := by

  have H₂ := IsPullback.of_hasPullback Tw.b₂ i₃
  have hs₂ : LocallyProjective K (pullback.snd Tw.b₂ i₃) :=
    lp_snd_of_isPullback H₂ (r₃ ≫ w) Tw.b₂Projective
  have hv₂c : f₂ ≫ i₃ = Tw.u₂ ≫ Tw.b₂ := Tw.right₂.symm
  let v₂ : Y₁ ⟶ pullback Tw.b₂ i₃ := pullback.lift Tw.u₂ f₂ Tw.right₂
  have hv₂t : v₂ ≫ pullback.fst Tw.b₂ i₃ = Tw.u₂ := pullback.lift_fst _ _ _
  have hv₂s : v₂ ≫ pullback.snd Tw.b₂ i₃ = f₂ := pullback.lift_snd _ _ _
  have : IsOpenImmersion (v₂ ≫ pullback.fst Tw.b₂ i₃) := by rw [hv₂t]; infer_instance
  have : IsOpenImmersion v₂ := IsOpenImmersion.of_comp v₂ (pullback.fst Tw.b₂ i₃)

  let t₂ := pullback.fst Tw.b₂ i₃
  have Hπ := IsPullback.of_hasPullback Tw.G₁.b t₂
  have : LocallyOfFiniteType (t₂ ≫ Tw.b₂ ≫ r₃ ≫ w) := by infer_instance
  have hπ : LocallyProjective K (pullback.snd Tw.G₁.b t₂) :=
    lp_snd_of_isPullback Hπ (Tw.b₂ ≫ r₃ ≫ w) Tw.G₁.rightProjective
  have H₁₂ : IsPullback (pullback.fst Tw.G₁.b t₂) (pullback.snd Tw.G₁.b t₂ ≫ pullback.snd Tw.b₂ i₃)
      (Tw.G₁.b ≫ Tw.b₂) i₃ := Hπ.paste_vert H₂
  have hs₁₂ : LocallyProjective K (pullback.snd Tw.G₁.b t₂ ≫ pullback.snd Tw.b₂ i₃) :=
    lp_snd_of_isPullback H₁₂ (r₃ ≫ w) Tw.βb₂Projective
  have hc₁₂ : Tw.G₁.u ≫ Tw.G₁.b = (f₁ ≫ v₂) ≫ t₂ := by
    rw [Tw.G₁.right, Category.assoc, hv₂t]
  let v₁₂ : X ⟶ pullback Tw.G₁.b t₂ := pullback.lift Tw.G₁.u (f₁ ≫ v₂) hc₁₂
  have hv₁₂t : v₁₂ ≫ pullback.fst Tw.G₁.b t₂ = Tw.G₁.u := pullback.lift_fst _ _ _
  have hv₁₂π : v₁₂ ≫ pullback.snd Tw.G₁.b t₂ = f₁ ≫ v₂ := pullback.lift_snd _ _ _
  have : IsOpenImmersion (v₁₂ ≫ pullback.fst Tw.G₁.b t₂) := by rw [hv₁₂t]; infer_instance
  have : IsOpenImmersion v₁₂ := IsOpenImmersion.of_comp v₁₂ (pullback.fst Tw.G₁.b t₂)

  let π := pullback.snd Tw.G₁.b t₂
  have Hτ := IsPullback.of_hasPullback π v₂
  have : LocallyOfFiniteType (v₂ ≫ pullback.snd Tw.b₂ i₃ ≫ i₃ ≫ r₃ ≫ w) := by infer_instance
  have hs₁ : LocallyProjective K (pullback.snd π v₂) :=
    lp_snd_of_isPullback Hτ (pullback.snd Tw.b₂ i₃ ≫ i₃ ≫ r₃ ≫ w) hπ
  have H₁ : IsPullback (pullback.fst π v₂ ≫ pullback.fst Tw.G₁.b t₂) (pullback.snd π v₂) Tw.G₁.b Tw.u₂ := by
    have h := Hτ.paste_horiz Hπ
    rwa [hv₂t] at h
  let v₁ : X ⟶ pullback π v₂ := pullback.lift v₁₂ f₁ hv₁₂π
  have hv₁τ : v₁ ≫ pullback.fst π v₂ = v₁₂ := pullback.lift_fst _ _ _
  have hv₁s : v₁ ≫ pullback.snd π v₂ = f₁ := pullback.lift_snd _ _ _
  have : IsOpenImmersion (v₁ ≫ pullback.fst π v₂) := by rw [hv₁τ]; infer_instance
  have : IsOpenImmersion v₁ := IsOpenImmersion.of_comp v₁ (pullback.fst π v₂)
  refine ⟨pullback π v₂, pullback Tw.b₂ i₃, pullback Tw.G₁.b t₂, v₁, pullback.snd π v₂, v₂,
    pullback.snd Tw.b₂ i₃, v₁₂, π ≫ pullback.snd Tw.b₂ i₃, t₂, pullback.fst Tw.G₁.b t₂,
    pullback.fst π v₂, π, inferInstance, MorphismProperty.pullback_snd _ _ inferInstance, inferInstance,
    MorphismProperty.pullback_snd _ _ inferInstance, inferInstance, inferInstance, hs₁, hs₂, hs₁₂,
    inferInstance, inferInstance, inferInstance, MorphismProperty.pullback_snd _ _ inferInstance, hπ,
    H₂, Hπ, Hτ, H₁₂, H₁, hv₁s, hv₂s, ?_, rfl, hv₂t, by rw [reassoc_of% hv₁τ, hv₁₂t], hv₁τ⟩
  rw [reassoc_of% hv₁₂π, hv₂s]

end WeilConjectures.Etale
end

end
