-- Prove2me | solution 1 for WeilConjectures.Etale.trace_surjective_closedPoint_of_stages
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:46:28.21719+00:00
-- url     : https://prove2.me/submissions/9ab88d10-c803-40ea-8e49-74346871e28b

import Mathlib
import Theorems.hex_4c.hex_0d.Thm_WeilConjectures_Etale_eq_closedPoint_of_tc
import Theorems.hex_16.hex_07.Thm_WeilConjectures_Etale_exists_affine_stage_refinement_bcW0_comp
import Theorems.hex_2f.hex_a6.Thm_WeilConjectures_Etale_higher_shriekGen_baseChange_cocycle
import Theorems.hex_63.hex_d5.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_of_etale
import Theorems.hex_2e.hex_30.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_stage
import Theorems.hex_51.hex_c9.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_strictHenselization
import Theorems.hex_b3.hex_73.Thm_WeilConjectures_Etale_sheafFiber_surjective_of_pullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.trace_surjective_closedPoint_of_stages`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] WeilConjectures.PoincareDuality.finite_Lam

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

lemma shriekGenMap_eq (W : Scheme.{0}) (h : W ⟶ V) [Etale h] :
    shriekGenMap ℓ j h ν = (shriekGenIso ℓ (h ≫ j) ν).hom ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h) ≫ (shriekGenIso ℓ j ν).inv := rfl

end Sigma

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}} (j : V ⟶ U) [AlgebraicGeometry.Etale j] (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁] (h₂ : W ⟶ V₁) [AlgebraicGeometry.Etale h₂] (ν : ℕ)

theorem shriekGenMap_comp_eq :
    shriekGenMap ℓ j (h₂ ≫ h₁) ν =
      reassocMap ℓ j h₁ h₂ ν ≫ shriekGenMap ℓ (h₁ ≫ j) h₂ ν ≫ shriekGenMap ℓ j h₁ ν := by
  have key : genHomOf (ℓ ^ (ν + 1)) (reassocObjHom j h₁ h₂) ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom (h₁ ≫ j) h₂) ≫
        genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h₁) =
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (h₂ ≫ h₁)) := by
    rw [genHomOf_comp, genHomOf_comp]
    congr 1
  rw [reassocMap, shriekGenMap_eq, shriekGenMap_eq, shriekGenMap_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% key]

end Functoriality

end FundCurve

end WeilConjectures.PoincareDuality
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)
open WeilConjectures.Etale.TorsionColim (zmodAb)

namespace WeilConjectures.Etale

namespace RScr

theorem affineStage_isEtale {B : Type} [CommRing B] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of B)) (i : I₀ s) : (RSL.phi s i).Etale := by
  have hV : AlgebraicGeometry.Etale ((J₀ s).obj i).1.hom := ((J₀ s).obj i).1.prop
  have hA : IsAffine ((𝟭 Scheme).obj ((J₀ s).obj i).1.left) := ((WeilConjectures.Etale.ShStalk.incl s).obj i).2
  have hB : IsAffine ((Functor.fromPUnit (Spec (CommRingCat.of B))).obj ((J₀ s).obj i).1.right) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  have h := HasRingHomProperty.appTop (P := @AlgebraicGeometry.Etale) ((J₀ s).obj i).1.hom hV
  rw [RSL.phi, CommRingCat.hom_comp]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv)) h

theorem isIso_hSBC_congr {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P')
    (p' : P' ⟶ Y') [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v v' : Y' ⟶ Y}
    (hv : v = v') (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (q : ℕ)
    (h : IsIso (higherShriekBaseChange j p j' p' hJ (hv ▸ hP) q)) :
    IsIso (higherShriekBaseChange j p j' p' hJ hP q) := by
  subst hv
  exact h

theorem specMap_default_closedPoint {R : CommRingCat.{0}} [IsLocalRing R] {Ω : Type} [Field Ω]
    (c : R →+* Ω) (hc : ∀ r : R, c r = 0 ↔ r ∈ IsLocalRing.maximalIdeal R) :
    Spec.map (CommRingCat.ofHom c) default = IsLocalRing.closedPoint R := by
  rw [Spec.map_apply]
  apply PrimeSpectrum.ext
  ext x
  change c x ∈ PrimeSpectrum.asIdeal (default : Spec (CommRingCat.of Ω)) ↔ _
  rw [@Ideal.eq_bot_of_prime _ _ _ (default : Spec (CommRingCat.of Ω)).isPrime, Ideal.mem_bot]
  exact hc x

theorem chain_abstract {C D : Type*} [Category C] [Category D] (Q : C ⥤ D) {X₀ X₂ Y₁ Z : D}
    {A₁ A₂ : C} (m₂ : X₀ ⟶ X₂) (α : X₀ ≅ Q.obj A₁) (ml : A₁ ⟶ A₂) (β₂ : Q.obj A₂ ≅ X₂) (β : Y₁ ≅ X₂)
    (X : Y₁ ⟶ Z) {Zl : C} (Y : A₂ ⟶ Zl) (cc : Q.obj Zl ⟶ Z)
    (hα : m₂ = α.hom ≫ Q.map ml ≫ β₂.hom) (hcoc : β.inv ≫ X = β₂.inv ≫ Q.map Y ≫ cc) :
    m₂ ≫ β.inv ≫ X = α.hom ≫ Q.map (ml ≫ Y) ≫ cc := by
  rw [hcoc, hα]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]

theorem trace_abstract {C D C' E : Type*} [Category C] [Category D] [Category C'] [Category E]
    (R : C ⥤ D) (P : D ⥤ E) (U1 : C ⥤ C') (Rl : C' ⥤ E) (bc : R ⋙ P ⟶ U1 ⋙ Rl) [IsIso bc] {G K : C}
    (aug : G ⟶ K) {Gl Kl : C'} (γ : Gl ≅ U1.obj G) (cu : U1.obj K ⟶ Kl) (augl : Gl ⟶ Kl)
    (hγ : γ.hom ≫ U1.map aug ≫ cu = augl) {Y : D} {Z : E} (T0 : R.obj K ⟶ Y) (cP : P.obj Y ⟶ Z)
    (Tl : Rl.obj Kl ⟶ Z) (hT : P.map T0 ≫ cP = bc.app K ≫ Rl.map cu ≫ Tl) :
    ((asIso bc).app G ≪≫ Rl.mapIso γ.symm).inv ≫ P.map (R.map aug ≫ T0) ≫ cP = Rl.map augl ≫ Tl := by
  have n := bc.naturality aug
  simp only [Functor.comp_map] at n
  have e : ((asIso bc).app G).inv ≫ bc.app G = 𝟙 _ := (asIso bc).inv_hom_id_app G
  rw [P.map_comp, Category.assoc, hT, reassoc_of% n, ← hγ, Iso.trans_inv, Category.assoc, reassoc_of% e]
  simp only [Functor.mapIso_inv, Iso.symm_inv, Functor.map_comp, Category.assoc]

theorem surj_iso' {B C : Ab.{1}} (e : B ≅ C) : Function.Surjective e.hom :=
  fun y => ⟨e.inv y, Iso.inv_hom_id_apply e y⟩

theorem surj_comp' {B C D : Ab.{1}} (f : B ⟶ C) (g : C ⟶ D) (hf : Function.Surjective f)
    (hg : Function.Surjective g) : Function.Surjective (f ≫ g) := by
  intro y
  obtain ⟨z, rfl⟩ := hg y
  obtain ⟨x, rfl⟩ := hf z
  exact ⟨x, rfl⟩

theorem stage_step (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {U P Y U₁ P₁ Y₁ U₂ P₂ Y₂ W₀ W₁ W₂ : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] (j₁ : U₁ ⟶ P₁) (p₁ : P₁ ⟶ Y₁) [IsOpenImmersion j₁]
    (j₂ : U₂ ⟶ P₂) (p₂ : P₂ ⟶ Y₂) [IsOpenImmersion j₂]
    {i₁ : P₁ ⟶ P} {u₁ : U₁ ⟶ U} {v₁ : Y₁ ⟶ Y} (hJ₁ : IsPullback u₁ j₁ j i₁) (hP₁ : IsPullback i₁ p₁ p v₁)
    [IsIso (higherShriekBaseChange j p j₁ p₁ hJ₁ hP₁ 2)] {v₂ : Y₂ ⟶ Y₁} {v : Y₂ ⟶ Y}
    (a : W₀ ⟶ U) [AlgebraicGeometry.Etale a] (a₁ : W₁ ⟶ U₁) [AlgebraicGeometry.Etale a₁]
    (a₂ : W₂ ⟶ U₂) [AlgebraicGeometry.Etale a₂] {w₂ : W₂ ⟶ W₁}
    (Z : Ab.{1}) (augB : shriekGen ℓ a ν ⟶ const U Z) (augl : shriekGen ℓ a₁ ν ⟶ const U₁ Z)
    (β : (smallEtalePullback v).obj ((RfShriek.higher j p 2).obj (shriekGen ℓ a ν)) ≅
      (RfShriek.higher j₂ p₂ 2).obj (shriekGen ℓ a₂ ν))
    (β₁ : (smallEtalePullback v₁).obj ((RfShriek.higher j p 2).obj (shriekGen ℓ a ν)) ≅
      (RfShriek.higher j₁ p₁ 2).obj (shriekGen ℓ a₁ ν))
    (β₂ : (smallEtalePullback v₂).obj ((RfShriek.higher j₁ p₁ 2).obj (shriekGen ℓ a₁ ν)) ≅
      (RfShriek.higher j₂ p₂ 2).obj (shriekGen ℓ a₂ ν))
    (γ₁ : shriekGen ℓ a₁ ν ≅ (smallEtalePullback u₁).obj (shriekGen ℓ a ν))
    (hβ₁ : β₁ = (asIso (higherShriekBaseChange j p j₁ p₁ hJ₁ hP₁ 2)).app (shriekGen ℓ a ν) ≪≫
      (RfShriek.higher j₁ p₁ 2).mapIso γ₁.symm)
    (hγ₁ : γ₁.hom ≫ (smallEtalePullback u₁).map augB ≫ (constIso u₁ Z).hom = augl)
    (P₂ : ∀ {V V' : Scheme.{0}} (h : V ⟶ W₁) [AlgebraicGeometry.Etale h] (h' : V' ⟶ W₂)
      [AlgebraicGeometry.Etale h'] {x : V' ⟶ V} (_ : IsPullback x h' h w₂),
      ∃ α : (RfShriek.higher j₂ p₂ 2).obj (shriekGen ℓ (h' ≫ a₂) ν) ≅
          (smallEtalePullback v₂).obj ((RfShriek.higher j₁ p₁ 2).obj (shriekGen ℓ (h ≫ a₁) ν)),
        (RfShriek.higher j₂ p₂ 2).map (shriekGenMap ℓ a₂ h' ν) =
          α.hom ≫ (smallEtalePullback v₂).map ((RfShriek.higher j₁ p₁ 2).map (shriekGenMap ℓ a₁ h ν)) ≫
            β₂.hom)
    (hcoc : ∀ (A : Ab.{1}) (t : (RfShriek.higher j p 2).obj (shriekGen ℓ a ν) ⟶ const Y A),
      β.inv ≫ (smallEtalePullback v).map t ≫ (constIso v A).hom =
        β₂.inv ≫ (smallEtalePullback v₂).map (β₁.inv ≫ (smallEtalePullback v₁).map t ≫
          (constIso v₁ A).hom) ≫ (constIso v₂ A).hom)
    (T_B : (RfShriek.higher j p 2).obj (const U Z) ⟶ const Y Z)
    (Tl : (RfShriek.higher j₁ p₁ 2).obj (const U₁ Z) ⟶ const Y₁ Z)
    (hT : (smallEtalePullback v₁).map T_B ≫ (constIso v₁ Z).hom =
      (higherShriekBaseChange j p j₁ p₁ hJ₁ hP₁ 2).app (const U Z) ≫
        (RfShriek.higher j₁ p₁ 2).map (constIso u₁ Z).hom ≫ Tl)
    {Z' : Ab.{1}} (e : Z ≅ Z')
    {V V' : Scheme.{0}} (g : V ⟶ W₁) [AlgebraicGeometry.Etale g] (h' : V' ⟶ W₂)
    [AlgebraicGeometry.Etale h'] {x : V' ⟶ V} (hH : IsPullback x h' g w₂)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Y₂) (t₁ : Spec (.of Ω) ⟶ Y₁)
    (ht : t₁ = t ≫ v₂)
    (hs : Function.Surjective ((Scheme.pointSmallEtale t₁).sheafFiber.map
      ((RfShriek.higher j₁ p₁ 2).map (shriekGenMap ℓ a₁ g ν) ≫ (RfShriek.higher j₁ p₁ 2).map augl ≫ Tl))) :
    Function.Surjective ((Scheme.pointSmallEtale t).sheafFiber.map
      ((RfShriek.higher j₂ p₂ 2).map (shriekGenMap ℓ a₂ h' ν) ≫
        β.inv ≫ (smallEtalePullback v).map ((RfShriek.higher j p 2).map augB ≫ T_B) ≫ (constIso v Z).hom ≫
          (constantSheaf (smallEtaleSiteTopology Y₂) Ab.{1}).map e.hom)) := by
  obtain ⟨α, hα⟩ := P₂ g h' hH
  have htl : β₁.inv ≫ (smallEtalePullback v₁).map ((RfShriek.higher j p 2).map augB ≫ T_B) ≫
      (constIso v₁ Z).hom = (RfShriek.higher j₁ p₁ 2).map augl ≫ Tl := by
    rw [hβ₁]
    exact trace_abstract (RfShriek.higher j p 2) (smallEtalePullback v₁) (smallEtalePullback u₁)
      (RfShriek.higher j₁ p₁ 2) (higherShriekBaseChange j p j₁ p₁ hJ₁ hP₁ 2) augB γ₁ (constIso u₁ Z).hom augl hγ₁
      T_B (constIso v₁ Z).hom Tl hT
  have hEq := chain_abstract (smallEtalePullback v₂) ((RfShriek.higher j₂ p₂ 2).map (shriekGenMap ℓ a₂ h' ν)) α
    ((RfShriek.higher j₁ p₁ 2).map (shriekGenMap ℓ a₁ g ν)) β₂ β
    ((smallEtalePullback v).map ((RfShriek.higher j p 2).map augB ≫ T_B) ≫ (constIso v Z).hom)
    (β₁.inv ≫ (smallEtalePullback v₁).map ((RfShriek.higher j p 2).map augB ≫ T_B) ≫ (constIso v₁ Z).hom)
    (constIso v₂ Z).hom hα (hcoc Z ((RfShriek.higher j p 2).map augB ≫ T_B))
  rw [htl] at hEq
  subst ht
  have key := sheafFiber_surjective_of_pullback v₂ Z _ _ α hEq t hs
  have hre : (RfShriek.higher j₂ p₂ 2).map (shriekGenMap ℓ a₂ h' ν) ≫ β.inv ≫
      (smallEtalePullback v).map ((RfShriek.higher j p 2).map augB ≫ T_B) ≫ (constIso v Z).hom ≫
        (constantSheaf (smallEtaleSiteTopology Y₂) Ab.{1}).map e.hom =
      ((RfShriek.higher j₂ p₂ 2).map (shriekGenMap ℓ a₂ h' ν) ≫ β.inv ≫
        (smallEtalePullback v).map ((RfShriek.higher j p 2).map augB ≫ T_B) ≫ (constIso v Z).hom) ≫
        (constantSheaf (smallEtaleSiteTopology Y₂) Ab.{1}).map e.hom := by
    simp only [Category.assoc]
  rw [hre, Functor.map_comp]
  exact surj_comp' _ _ key (surj_iso' ((Scheme.pointSmallEtale t).sheafFiber.mapIso
    ((constantSheaf (smallEtaleSiteTopology Y₂) Ab.{1}).mapIso e)))

theorem surj_of_factor {C D : Type*} [Category C] [Category D] (F : D ⥤ Ab.{1}) (R : C ⥤ D)
    {X X' Y : C} {Z : D} (m : X ⟶ Y) (m' : X' ⟶ Y) (k : X' ⟶ X) (hm : m' = k ≫ m) (τ : R.obj Y ⟶ Z)
    (h : Function.Surjective (F.map (R.map m' ≫ τ))) : Function.Surjective (F.map (R.map m ≫ τ)) := by
  subst hm
  rw [R.map_comp, Category.assoc, F.map_comp] at h
  intro z
  obtain ⟨x, hx⟩ := h z
  exact ⟨_, hx⟩

theorem capp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g) x = g (f x) := rfl

def e₀ (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) : zmodAb.{0} (ℓ ^ (ν + 1)) ≅ Lam.{0} ℓ ν :=
  AddEquiv.toAddCommGrpIso (AddEquiv.ulift.trans AddEquiv.ulift.symm)

end RScr

open RScr in

/-- Surjectivity at the closed point from surjectivity at the stages -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {W₀ : Scheme.{0}}
    (j₀ : W₀ ⟶ W) [AlgebraicGeometry.Etale j₀] [IsAffine W₀] (w₀ : W₀) {Ω₀ : Type} [Field Ω₀]
    [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ Spec (.of B)) (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ)
    (T_B : (RfShriek.higher e D.f 2).obj (const W (zmodAb (ℓ ^ (ν + 1)))) ⟶ const (Spec (.of B)) (zmodAb (ℓ ^ (ν + 1))))
    (T : ∀ l : I₀ s, (RfShriek.higher (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) 2).obj (const (bcW D e (RSL.phi s l)) (zmodAb (ℓ ^ (ν + 1)))) ⟶
      const (Spec (.of ((RSL.Rf s).obj (op l)))) (zmodAb (ℓ ^ (ν + 1))))
    (hT : ∀ l : I₀ s,
      (smallEtalePullback (Spec.map (CommRingCat.ofHom (RSL.phi s l)))).map T_B ≫ (constIso (Spec.map (CommRingCat.ofHom (RSL.phi s l))) (zmodAb (ℓ ^ (ν + 1)))).hom =
        (higherShriekBaseChange e D.f (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))))
            (IsPullback.of_hasPullback e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))))) (IsPullback.of_hasPullback D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) 2).app
            (const W (zmodAb (ℓ ^ (ν + 1)))) ≫
          (RfShriek.higher (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) 2).map
            (constIso (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))))) (zmodAb (ℓ ^ (ν + 1)))).hom ≫ T l)
    (H : ∀ (l : I₀ s) {V : Scheme.{0}} [IsAffine V] (g : V ⟶ bcW₀ D e j₀ (RSL.phi s l))
      [AlgebraicGeometry.Etale g] (y : V), pullback.fst j₀ _ (g y) = w₀ →
      ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (c : OSh s →+* Ω),
        (∀ r : OSh s, c r = 0 ↔ r ∈ IsLocalRing.maximalIdeal (OSh s)) →
        (g ≫ bcPi D e j₀ (RSL.phi s l)) y =
          (Spec.map (CommRingCat.ofHom (c.comp (RSL.psi s l).hom))) default →
        Function.Surjective ((Scheme.pointSmallEtale
            (Spec.map (CommRingCat.ofHom (c.comp (RSL.psi s l).hom)))).sheafFiber.map
          ((RfShriek.higher (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s l)) g ν) ≫
            (RfShriek.higher (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) 2).map ((shriekGenIso ℓ (bcJ₀ D e j₀ (RSL.phi s l)) ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso (bcJ₀ D e j₀ (RSL.phi s l))).inv ≫
                (genShriekIso (bcJ₀ D e j₀ (RSL.phi s l)) (ℓ ^ (ν + 1)) (termObj (bcW₀ D e j₀ (RSL.phi s l)))).hom ≫
                (shriek (bcJ₀ D e j₀ (RSL.phi s l))).map (genTermIso (bcW₀ D e j₀ (RSL.phi s l)) (ℓ ^ (ν + 1))).hom ≫ etaleAug (bcJ₀ D e j₀ (RSL.phi s l)) (zmodAb (ℓ ^ (ν + 1)))) ≫ T l))) :
    ∃ τ : (bcHigher D e (algebraMap B (OSh s)) 2).obj
        (shriekGen ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) ν) ⟶
        const (Spec (OSh s)) (Lam.{0} ℓ ν),
      ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (c : OSh s →+* Ω)
        (_ : ∀ r : OSh s, c r = 0 ↔ r ∈ IsLocalRing.maximalIdeal (OSh s))
        {U : Scheme.{0}} (j : U ⟶ bcW₀ D e j₀ (algebraMap B (OSh s))) [AlgebraicGeometry.Etale j]
        [IsAffine U] (y : U), pullback.fst j₀ _ (j y) = w₀ →
        Function.Surjective ((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom c))).sheafFiber.map
          ((bcHigher D e (algebraMap B (OSh s)) 2).map
            (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) j ν) ≫ τ)) := by

  haveI : IsProper D.f := D.fac ▸ inferInstance
  have hσ : (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s)))) = tc s := by
    change Spec.map (CommRingCat.ofHom (Spec.preimage (tc s)).hom) = tc s
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hJ : @IsPullback _ _ (bcW D e (algebraMap B (OSh s))) W (bcP D (algebraMap B (OSh s))) D.X (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))))
      (bcE D e (algebraMap B (OSh s))) e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))) := IsPullback.of_hasPullback _ _
  have hP : @IsPullback _ _ (bcP D (algebraMap B (OSh s))) D.X (Spec (.of (OSh s))) (Spec (.of B)) (pullback.fst D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s)))))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))) D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s)))) := IsPullback.of_hasPullback _ _
  have hA : @IsPullback _ _ (bcW₀ D e j₀ (algebraMap B (OSh s))) W₀ (bcW D e (algebraMap B (OSh s))) W (pullback.fst j₀ (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s)))))))
      (bcJ₀ D e j₀ (algebraMap B (OSh s))) j₀ (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s)))))) :=
    IsPullback.of_hasPullback _ _
  haveI : IsIso (higherShriekBaseChange e D.f (bcE D e (algebraMap B (OSh s))) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))) hJ hP 2) :=
    isIso_hSBC_congr _ _ _ _ hσ hJ hP 2
      (isIso_higherShriekBaseChange_strictHenselization s e D.f (bcE D e (algebraMap B (OSh s))) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))) hJ
        (hσ ▸ hP) 2)
  obtain ⟨β, hβ⟩ := higher_shriekGen_baseChange_cocycle ℓ e D.f (bcE D e (algebraMap B (OSh s))) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))) hJ hP 2
    j₀ (bcJ₀ D e j₀ (algebraMap B (OSh s))) hA ν
  refine ⟨β.inv ≫ (smallEtalePullback (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))).map ((RfShriek.higher e D.f 2).map ((shriekGenIso ℓ j₀ ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso j₀).inv ≫
        (genShriekIso j₀ (ℓ ^ (ν + 1)) (termObj W₀)).hom ≫
        (shriek j₀).map (genTermIso W₀ (ℓ ^ (ν + 1))).hom ≫ etaleAug j₀ (zmodAb (ℓ ^ (ν + 1)))) ≫ T_B) ≫
    (constIso (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s)))) (zmodAb (ℓ ^ (ν + 1)))).hom ≫
    (constantSheaf (smallEtaleSiteTopology (Spec (OSh s))) Ab.{1}).map (e₀ ℓ ν).hom, ?_⟩
  intro Ω _ _ c hc U j _ _ y hy

  obtain ⟨l, iP, iW, iW₀, hP₂, hJ₂, hA₂, hf, hPf, hJf, hv, V, hV, g, hg, r, hr, hu⟩ :=
    WeilConjectures.Etale.exists_affine_stage_refinement_bcW0_comp D e j₀ s j y
  have hJ₁ : @IsPullback _ _ (bcW D e (RSL.phi s l)) W (bcP D (RSL.phi s l)) D.X (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))))
      (bcE D e (RSL.phi s l)) e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) := IsPullback.of_hasPullback _ _
  have hP₁ : @IsPullback _ _ (bcP D (RSL.phi s l)) D.X (Spec (.of ((RSL.Rf s).obj (op l)))) (Spec (.of B)) (pullback.fst D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))) := IsPullback.of_hasPullback _ _
  have hA₁ : @IsPullback _ _ (bcW₀ D e j₀ (RSL.phi s l)) W₀ (bcW D e (RSL.phi s l)) W (pullback.fst j₀ (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))))))
      (bcJ₀ D e j₀ (RSL.phi s l)) j₀ (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))))) :=
    IsPullback.of_hasPullback _ _
  haveI : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (RSL.phi s l))) :=
    (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).2 (affineStage_isEtale s l)
  haveI : IsIso (higherShriekBaseChange e D.f (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) hJ₁ hP₁ 2) :=
    isIso_higherShriekBaseChange_of_etale _ _ _ _ hJ₁ hP₁ 2
  have hψ : Spec.map (RSL.psi s l) =
      Spec.map (CommRingCat.ofHom ((RSL.coc s).ι.app (Opposite.op l)).hom) := rfl
  haveI : IsIso (higherShriekBaseChange (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) (bcE D e (algebraMap B (OSh s)))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))) hJ₂ hP₂ 2) :=
    isIso_hSBC_congr _ _ _ _ hψ hJ₂ hP₂ 2
      (isIso_higherShriekBaseChange_stage D e s l 2 (bcE D e (algebraMap B (OSh s))) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))) hJ₂ (hψ ▸ hP₂))
  obtain ⟨β₁, β₂, ⟨γ₁, hβ₁, hγ₁⟩, ⟨γ₂, hβ₂, hγ₂⟩, P₁, P₂, hcoc⟩ :=
    hβ (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) hJ₁ hP₁ hJ₂ hP₂ hJf hPf hv.symm
      (bcJ₀ D e j₀ (RSL.phi s l)) hA₁ hA₂ hf
  obtain ⟨z, rfl⟩ := hu
  haveI : AlgebraicGeometry.Etale (r ≫ j) := hr ▸ inferInstance
  haveI : AlgebraicGeometry.Etale r := AlgebraicGeometry.Etale.of_comp r j
  have hH : IsPullback (pullback.fst g iW₀) (r ≫ j) g iW₀ := hr ▸ IsPullback.of_hasPullback g iW₀

  have e1 : g (pullback.fst g iW₀ z) = iW₀ (j (r z)) := by
    rw [← capp (pullback.fst g iW₀) g z, pullback.condition, capp, ← hr, capp]
  have hyw : pullback.fst j₀ _ (g (pullback.fst g iW₀ z)) = w₀ := by
    rw [e1, ← capp iW₀ (pullback.fst j₀ _) (j (r z)), hf]
    exact hy
  have sq : iW₀ ≫ bcPi D e j₀ (RSL.phi s l) = bcPi D e j₀ (algebraMap B (OSh s)) ≫ Spec.map (RSL.psi s l) := by
    show iW₀ ≫ bcJ₀ D e j₀ (RSL.phi s l) ≫ bcE D e (RSL.phi s l) ≫ pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))) =
      (bcJ₀ D e j₀ (algebraMap B (OSh s)) ≫ bcE D e (algebraMap B (OSh s)) ≫ pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))) ≫
        Spec.map (RSL.psi s l)
    rw [← Category.assoc iW₀, hA₂.w, Category.assoc, ← Category.assoc iW, hJ₂.w, Category.assoc, hP₂.w]
    simp only [Category.assoc]
  have sqσ : bcPi D e j₀ (algebraMap B (OSh s)) ≫ Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))) =
      pullback.fst j₀ (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s)))))) ≫ j₀ ≫ e ≫ D.f := by
    show (bcJ₀ D e j₀ (algebraMap B (OSh s)) ≫ bcE D e (algebraMap B (OSh s)) ≫ pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))) = _
    rw [Category.assoc, Category.assoc, ← hP.w, ← Category.assoc (bcE D e (algebraMap B (OSh s))), ← hJ.w, Category.assoc,
      ← Category.assoc (bcJ₀ D e j₀ (algebraMap B (OSh s))), ← hA.w]
    simp only [Category.assoc]
  have htc : tc s (bcPi D e j₀ (algebraMap B (OSh s)) (j (r z))) = s default := by
    rw [← hσ, ← capp, sqσ, capp, hy]
    exact hws
  have hcl : bcPi D e j₀ (algebraMap B (OSh s)) (j (r z)) = Spec.map (CommRingCat.ofHom c) default :=
    (eq_closedPoint_of_tc s _ htc).trans (specMap_default_closedPoint c hc).symm
  have hyc : (g ≫ bcPi D e j₀ (RSL.phi s l)) (pullback.fst g iW₀ z) =
      (Spec.map (CommRingCat.ofHom (c.comp (RSL.psi s l).hom))) default := by
    rw [capp, e1, ← capp iW₀, sq, capp, hcl, ← capp, ← Spec.map_comp]
    rfl
  have hs := H l g (pullback.fst g iW₀ z) hyw c hc hyc
  have key := stage_step ℓ ν _ _ _ _ _ _ hJ₁ hP₁ _ _ _ _
    ((shriekGenIso ℓ j₀ ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso j₀).inv ≫
        (genShriekIso j₀ (ℓ ^ (ν + 1)) (termObj W₀)).hom ≫
        (shriek j₀).map (genTermIso W₀ (ℓ ^ (ν + 1))).hom ≫ etaleAug j₀ (zmodAb (ℓ ^ (ν + 1))))
    ((shriekGenIso ℓ (bcJ₀ D e j₀ (RSL.phi s l)) ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso (bcJ₀ D e j₀ (RSL.phi s l))).inv ≫
        (genShriekIso (bcJ₀ D e j₀ (RSL.phi s l)) (ℓ ^ (ν + 1)) (termObj (bcW₀ D e j₀ (RSL.phi s l)))).hom ≫
        (shriek (bcJ₀ D e j₀ (RSL.phi s l))).map (genTermIso (bcW₀ D e j₀ (RSL.phi s l)) (ℓ ^ (ν + 1))).hom ≫ etaleAug (bcJ₀ D e j₀ (RSL.phi s l)) (zmodAb (ℓ ^ (ν + 1))))
    β β₁ β₂ γ₁ hβ₁ hγ₁ P₂ hcoc T_B (T l) (hT l)
    (e₀ ℓ ν) g (r ≫ j) hH (Spec.map (CommRingCat.ofHom c))
    _ (by rw [← Spec.map_comp]; rfl) hs
  exact surj_of_factor _ _ _ _ _
    ((shriekGenMap_comp_eq ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) j r ν).trans
      (Category.assoc _ _ _).symm) _ key

end WeilConjectures.Etale
end

end
