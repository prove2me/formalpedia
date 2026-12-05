-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.reduced_geometric_generic_length
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:43:57.476851+00:00
-- url     : https://prove2.me/submissions/fe7f1352-d830-49f0-b91a-032e0667fa48

import Mathlib
import Definitions.hex_33.hex_c1.Def_WeilConjectures_CurveTrace_Nonreduced_ReducedTransferCoeffHeavy
import Theorems.hex_90.hex_3d.Thm_WeilConjectures_CurveTrace_Nonreduced_eq_genericPoint_of_locallyQuasiFinite
import Theorems.hex_b7.hex_ee.Thm_WeilConjectures_CurveTrace_Nonreduced_exists_ringEquiv_stalk_pullback_closedImmersion
import Theorems.hex_cf.hex_34.Thm_WeilConjectures_CurveTrace_Nonreduced_flat_of_isField_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.reduced_geometric_generic_length`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open WeilConjectures.CurveTrace (genericMultiplicity)

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem ringLength_congr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  rw [Module.length_eq_height, Module.length_eq_height]
  change Order.height (⊤ : Ideal R) = Order.height (⊤ : Ideal S)
  simpa only [OrderIso.map_top] using
    (Order.height_orderIso e.idealComapOrderIso (⊤ : Ideal S))

private theorem length_quotient_of_surjective {B D : Type*} [CommRing B] [CommRing D]
    (ψ : B →+* D) (hψ : Function.Surjective ψ) (I : Ideal B) (hI : RingHom.ker ψ = I) :
    Module.length B (B ⧸ I) = Module.length D D := by
  subst hI
  letI : Algebra B D := ψ.toAlgebra
  let g : B →ₐ[B] D := IsScalarTower.toAlgHom B B D
  have hg : Function.Surjective g := hψ
  exact ((Ideal.quotientKerAlgEquivOfSurjective hg).toLinearEquiv.length_eq).trans
    (Module.length_eq_of_surjective hψ)

private theorem length_quot_self {B : Type*} [CommRing B] (J : Ideal B) :
    Module.length B (B ⧸ J) = Module.length (B ⧸ J) (B ⧸ J) :=
  length_quotient_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective J Ideal.mk_ker

private theorem length_quot_congr {B B' : Type*} [CommRing B] [CommRing B'] (σ : B ≃+* B') (J : Ideal B) :
    Module.length B (B ⧸ J) = Module.length B' (B' ⧸ J.map (σ : B →+* B')) := by
  rw [length_quot_self, length_quot_self]
  exact ringLength_congr (Ideal.quotientEquiv J (J.map (σ : B →+* B')) σ rfl)

private theorem local_flat_length_formula (A B : Type) [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B] :
    Module.length B B = Module.length A A *
      Module.length B (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) := by
  have h := IsLocalRing.length_baseChange A B A
  rw [(TensorProduct.AlgebraTensorModule.rid A B B).length_eq] at h
  exact h

private theorem map_maximalIdeal_equiv {A A₀ : Type*} [CommRing A] [CommRing A₀] [IsLocalRing A]
    [IsLocalRing A₀] (τ : A ≃+* A₀) :
    (IsLocalRing.maximalIdeal A).map (τ : A →+* A₀) = IsLocalRing.maximalIdeal A₀ := by
  ext x
  rw [Ideal.map_comap_of_equiv, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, mem_nonunits_iff]
  exact not_congr (isUnit_map_iff τ.symm x)

private theorem map_maximalIdeal_comp_equiv {A A₀ B : Type*} [CommRing A] [CommRing A₀] [CommRing B]
    [IsLocalRing A] [IsLocalRing A₀] (τ : A ≃+* A₀) (φ₀ : A₀ →+* B) (ψ : A →+* B)
    (h : ψ = φ₀.comp (τ : A →+* A₀)) :
    (IsLocalRing.maximalIdeal A).map ψ = (IsLocalRing.maximalIdeal A₀).map φ₀ := by
  rw [h, ← Ideal.map_map, map_maximalIdeal_equiv]

private def fibLen {Z X : Scheme.{0}} (g : Z ⟶ X) (z : Z) : ℕ∞ :=
  Module.length (Z.presheaf.stalk z)
    (Z.presheaf.stalk z ⧸ (IsLocalRing.maximalIdeal (X.presheaf.stalk (g z))).map (g.stalkMap z).hom)

private theorem length_stalk_of_flat {Z X : Scheme.{0}} (g : Z ⟶ X) [Flat g] (z : Z) :
    Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z) =
      Module.length (X.presheaf.stalk (g z)) (X.presheaf.stalk (g z)) * fibLen g z := by
  letI : Algebra (X.presheaf.stalk (g z)) (Z.presheaf.stalk z) := (g.stalkMap z).hom.toAlgebra
  haveI : Module.Flat (X.presheaf.stalk (g z)) (Z.presheaf.stalk z) := Flat.stalkMap g z
  haveI : IsLocalHom (algebraMap (X.presheaf.stalk (g z)) (Z.presheaf.stalk z)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap z).hom)
  exact local_flat_length_formula _ _

private theorem length_stalk_openImm {S₀ S : Scheme.{0}} (a : S₀ ⟶ S) [IsOpenImmersion a] (z : S₀) :
    Module.length (S.presheaf.stalk (a z)) (S.presheaf.stalk (a z)) =
      Module.length (S₀.presheaf.stalk z) (S₀.presheaf.stalk z) := by
  have : IsIso (a.stalkMap z) := inferInstance
  exact ringLength_congr (asIso (a.stalkMap z)).commRingCatIsoToRingEquiv

private theorem fibLen_comp_left {Z₀ Z X : Scheme.{0}} (a : Z₀ ⟶ Z) [IsOpenImmersion a] (g : Z ⟶ X)
    (z : Z₀) : fibLen (a ≫ g) z = fibLen g (a z) := by
  have : IsIso (a.stalkMap z) := inferInstance
  have hc : ((a ≫ g).stalkMap z).hom =
      ((asIso (a.stalkMap z)).commRingCatIsoToRingEquiv : _ →+* _).comp (g.stalkMap (a z)).hom := by
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  have hI : (IsLocalRing.maximalIdeal (X.presheaf.stalk (g (a z)))).map ((a ≫ g).stalkMap z).hom =
      ((IsLocalRing.maximalIdeal (X.presheaf.stalk (g (a z)))).map (g.stalkMap (a z)).hom).map
        ((asIso (a.stalkMap z)).commRingCatIsoToRingEquiv : _ →+* _) := by
    rw [Ideal.map_map, hc]
    rfl
  exact (congrArg (fun J : Ideal (Z₀.presheaf.stalk z) =>
    Module.length (Z₀.presheaf.stalk z) (Z₀.presheaf.stalk z ⧸ J)) hI).trans
    (length_quot_congr (asIso (a.stalkMap z)).commRingCatIsoToRingEquiv _).symm

private theorem fibLen_comp_right {Z U X : Scheme.{0}} (g₀ : Z ⟶ U) (ι : U ⟶ X) [IsOpenImmersion ι]
    (z : Z) : fibLen (g₀ ≫ ι) z = fibLen g₀ z := by
  have : IsIso (ι.stalkMap (g₀ z)) := inferInstance
  have hc : ((g₀ ≫ ι).stalkMap z).hom =
      (g₀.stalkMap z).hom.comp ((asIso (ι.stalkMap (g₀ z))).commRingCatIsoToRingEquiv :
        X.presheaf.stalk (ι (g₀ z)) →+* U.presheaf.stalk (g₀ z)) := by
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  exact congrArg (fun J : Ideal (Z.presheaf.stalk z) =>
    Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z ⧸ J))
    (map_maximalIdeal_comp_equiv (asIso (ι.stalkMap (g₀ z))).commRingCatIsoToRingEquiv
      (g₀.stalkMap z).hom ((g₀ ≫ ι).stalkMap z).hom hc)

private theorem isReduced_reduction (X : Scheme.{0}) : AlgebraicGeometry.IsReduced (reduction X) := by
  haveI : ∀ U : X.affineOpens,
      AlgebraicGeometry.IsReduced (X.nilradical.subschemeCover.openCover.X U) := fun U => by
    haveI : _root_.IsReduced (Γ(X, U) ⧸ X.nilradical.ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (by
        change (Ideal.radical _).IsRadical
        exact Ideal.radical_isRadical _)
    exact inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (Γ(X, U) ⧸ X.nilradical.ideal U))))
  exact IsReduced.of_openCover _ X.nilradical.subschemeCover.openCover

private theorem stalkMap_comp_nilpotent_eq_zero {W S X' : Scheme.{0}} [AlgebraicGeometry.IsReduced X']
    (f₁ : W ⟶ X') (i : X' ⟶ S) (w : W) (m : S.presheaf.stalk (i (f₁ w))) (hm : IsNilpotent m) :
    ((f₁ ≫ i).stalkMap w).hom m = 0 := by
  rw [Scheme.Hom.stalkMap_comp]
  change (f₁.stalkMap w).hom ((i.stalkMap (f₁ w)).hom m) = 0
  have h0 : (i.stalkMap (f₁ w)).hom m = 0 := (hm.map (i.stalkMap (f₁ w)).hom).eq_zero
  rw [h0, map_zero]

private theorem stalkMap_nilpotent_eq_zero {W S X' : Scheme.{0}} [AlgebraicGeometry.IsReduced X']
    (q : W ⟶ S) (f₁ : W ⟶ X') (i : X' ⟶ S) (fac : q = f₁ ≫ i) (w : W) (m : S.presheaf.stalk (q w))
    (hm : IsNilpotent m) : (q.stalkMap w).hom m = 0 := by
  subst fac
  exact stalkMap_comp_nilpotent_eq_zero f₁ i w m hm

set_option backward.isDefEq.respectTransparency.types false in
private theorem length_stalk_model {R : Type} [CommRing R] {X' Z : Scheme.{0}}
    (i : X' ⟶ Spec (CommRingCat.of R)) [IsClosedImmersion i] [AlgebraicGeometry.IsReduced X']
    (g : Z ⟶ Spec (CommRingCat.of R)) (w : ↥(pullback i g))
    (hnil : ∀ m ∈ IsLocalRing.maximalIdeal
      ((Spec (CommRingCat.of R)).presheaf.stalk (g ((pullback.snd i g) w))), IsNilpotent m) :
    Module.length ((pullback i g).presheaf.stalk w) ((pullback i g).presheaf.stalk w) =
      fibLen g ((pullback.snd i g) w) := by
  obtain ⟨e, he⟩ := exists_ringEquiv_stalk_pullback_closedImmersion i g w
  have hc : (Z.presheaf.germ ⊤ ((pullback.snd i g).base w) trivial).hom.comp
        (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) =
      (g.stalkMap ((pullback.snd i g) w)).hom.comp
        (((Spec (CommRingCat.of R)).presheaf.germ ⊤ (g ((pullback.snd i g) w)) trivial).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) := by
    refine RingHom.ext fun r => ?_
    exact (Scheme.Hom.germ_stalkMap_apply g ⊤ ((pullback.snd i g) w) trivial _).symm
  have hJK : (RingHom.ker (i.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).map
        ((Z.presheaf.germ ⊤ ((pullback.snd i g).base w) trivial).hom.comp
          (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)) =
      ((RingHom.ker (i.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).map
        (((Spec (CommRingCat.of R)).presheaf.germ ⊤ (g ((pullback.snd i g) w)) trivial).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).map (g.stalkMap ((pullback.snd i g) w)).hom := by
    rw [hc, ← Ideal.map_map]
  have hker : ∀ b, ((pullback.snd i g).stalkMap w).hom b = 0 ↔
      b ∈ ((RingHom.ker (i.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).map
        (((Spec (CommRingCat.of R)).presheaf.germ ⊤ (g ((pullback.snd i g) w)) trivial).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).map (g.stalkMap ((pullback.snd i g) w)).hom := by
    intro b
    rw [← hJK, ← Ideal.Quotient.eq_zero_iff_mem, ← he b]
    exact (map_eq_zero_iff e e.injective).symm
  have hsup : (IsLocalRing.maximalIdeal
      ((Spec (CommRingCat.of R)).presheaf.stalk (g ((pullback.snd i g) w)))).map
        (g.stalkMap ((pullback.snd i g) w)).hom ≤
      ((RingHom.ker (i.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).map
        (((Spec (CommRingCat.of R)).presheaf.germ ⊤ (g ((pullback.snd i g) w)) trivial).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).map (g.stalkMap ((pullback.snd i g) w)).hom := by
    rw [Ideal.map_le_iff_le_comap]
    intro m hm
    rw [Ideal.mem_comap, ← hker]
    have h0 := stalkMap_nilpotent_eq_zero (pullback.snd i g ≫ g) (pullback.fst i g) i
      pullback.condition.symm w m (hnil m hm)
    rw [Scheme.Hom.stalkMap_comp] at h0
    exact h0
  have hsub : (RingHom.ker (i.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).map
        (((Spec (CommRingCat.of R)).presheaf.germ ⊤ (g ((pullback.snd i g) w)) trivial).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) ≤ IsLocalRing.maximalIdeal
      ((Spec (CommRingCat.of R)).presheaf.stalk (g ((pullback.snd i g) w))) := by
    refine IsLocalRing.le_maximalIdeal fun htop => ?_
    have h1 : ((pullback.snd i g).stalkMap w).hom 1 = 0 := by
      rw [hker, htop, Ideal.map_top]
      exact Submodule.mem_top
    rw [map_one] at h1
    exact one_ne_zero h1
  have hJ := hJK.trans (le_antisymm (Ideal.map_mono hsub) hsup)
  exact ((ringLength_congr e).trans (length_quot_self _).symm).trans
    (congrArg (fun J : Ideal (Z.presheaf.stalk ((pullback.snd i g) w)) =>
      Module.length (Z.presheaf.stalk ((pullback.snd i g) w))
        (Z.presheaf.stalk ((pullback.snd i g) w) ⧸ J)) hJ)

private theorem exists_affine_chart (X : Scheme.{0}) (x : X) :
    ∃ (R : Type) (_ : CommRing R) (ι : Spec (CommRingCat.of R) ⟶ X), IsOpenImmersion ι ∧ x ∈ Set.range ι := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU' : IsAffineOpen U := hU
  exact ⟨Γ(X, U), inferInstance, hU'.fromSpec, (show IsOpenImmersion hU'.fromSpec from inferInstance),
    by rw [hU'.range_fromSpec]; exact hxU⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem length_stalk_pullback_reduced {X X' Z : Scheme.{0}} (i : X' ⟶ X) [IsClosedImmersion i]
    [AlgebraicGeometry.IsReduced X'] (g : Z ⟶ X) (w : ↥(pullback i g))
    (hnil : ∀ m ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (g ((pullback.snd i g) w))), IsNilpotent m) :
    Module.length ((pullback i g).presheaf.stalk w) ((pullback i g).presheaf.stalk w) =
      fibLen g ((pullback.snd i g) w) := by
  obtain ⟨R, _, ι, hι, hx⟩ := exists_affine_chart X (g ((pullback.snd i g) w))
  have e₁ : pullback.snd i ι ≫ ι = pullback.fst i ι ≫ i := pullback.condition.symm
  have e₂ : pullback.snd g ι ≫ ι = pullback.fst g ι ≫ g := pullback.condition.symm
  haveI : AlgebraicGeometry.IsReduced (pullback i ι) := isReduced_of_isOpenImmersion (pullback.fst i ι)

  have hw : w ∈ Set.range (pullback.map (pullback.snd i ι) (pullback.snd g ι) i g (pullback.fst i ι)
      (pullback.fst g ι) ι e₁ e₂) := by
    rw [Scheme.Pullback.range_map, Scheme.Pullback.range_fst, Scheme.Pullback.range_fst]
    refine ⟨?_, hx⟩
    change i ((pullback.fst i g) w) ∈ Set.range ι
    have hcond : i ((pullback.fst i g) w) = g ((pullback.snd i g) w) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
    rw [hcond]
    exact hx
  obtain ⟨w₀, rfl⟩ := hw
  have hsnd : pullback.map (pullback.snd i ι) (pullback.snd g ι) i g (pullback.fst i ι)
      (pullback.fst g ι) ι e₁ e₂ ≫ pullback.snd i g =
      pullback.snd (pullback.snd i ι) (pullback.snd g ι) ≫ pullback.fst g ι := pullback.lift_snd _ _ _
  have hpt : (pullback.snd i g) ((pullback.map (pullback.snd i ι) (pullback.snd g ι) i g (pullback.fst i ι)
      (pullback.fst g ι) ι e₁ e₂) w₀) =
      (pullback.fst g ι) ((pullback.snd (pullback.snd i ι) (pullback.snd g ι)) w₀) := by
    rw [← Scheme.Hom.comp_apply, hsnd, Scheme.Hom.comp_apply]
  rw [length_stalk_openImm, hpt, ← fibLen_comp_left]
  have hg : pullback.fst g ι ≫ g = pullback.snd g ι ≫ ι := pullback.condition
  rw [hg, fibLen_comp_right]
  refine length_stalk_model (pullback.snd i ι) (pullback.snd g ι) w₀ fun m hm => ?_

  have hpt' : ι ((pullback.snd g ι) ((pullback.snd (pullback.snd i ι) (pullback.snd g ι)) w₀)) =
      g ((pullback.snd i g) ((pullback.map (pullback.snd i ι) (pullback.snd g ι) i g (pullback.fst i ι)
        (pullback.fst g ι) ι e₁ e₂) w₀)) := by
    rw [hpt]
    change (pullback.snd g ι ≫ ι) ((pullback.snd (pullback.snd i ι) (pullback.snd g ι)) w₀) =
      (pullback.fst g ι ≫ g) ((pullback.snd (pullback.snd i ι) (pullback.snd g ι)) w₀)
    rw [hg]
  have hnil' : ∀ m ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk
      (ι ((pullback.snd g ι) ((pullback.snd (pullback.snd i ι) (pullback.snd g ι)) w₀)))),
      IsNilpotent m := hpt' ▸ hnil
  have hiso : IsIso (ι.stalkMap
    ((pullback.snd g ι) ((pullback.snd (pullback.snd i ι) (pullback.snd g ι)) w₀))) := inferInstance
  obtain ⟨m', rfl⟩ := (ConcreteCategory.bijective_of_isIso (ι.stalkMap
    ((pullback.snd g ι) ((pullback.snd (pullback.snd i ι) (pullback.snd g ι)) w₀)))).2 m
  refine (hnil' m' ((IsLocalRing.mem_maximalIdeal m').mpr fun hu => ?_)).map _
  exact (IsLocalRing.mem_maximalIdeal _).mp hm (hu.map _)

private theorem maximalIdeal_generic_nilpotent (X : Scheme.{0}) [IrreducibleSpace X] :
    ∀ m ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (genericPoint X)), IsNilpotent m := by
  have hMax : IsMax (genericPoint X) := fun x _ => genericPoint_specializes x
  have hZero : ringKrullDim (X.presheaf.stalk (genericPoint X)) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr hMax]
    rfl
  haveI : Ring.KrullDimLE 0 (X.presheaf.stalk (genericPoint X)) := Ring.krullDimLE_iff.mpr hZero.le
  intro m hm
  have hj := Ring.jacobson_eq_nilradical_of_krullDimLE_zero (X.presheaf.stalk (genericPoint X))
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at hj
  rw [hj] at hm
  exact hm

set_option backward.isDefEq.respectTransparency.types false in

private theorem length_fibre_reduction {X X' P S T : Scheme.{0}} (F : X ⟶ P) (s : S ⟶ P) [Flat s]
    (rs : X' ⟶ X) [IsClosedImmersion rs] [AlgebraicGeometry.IsReduced X'] (F' : X' ⟶ P)
    (hF : rs ≫ F = F') (x : T ⟶ pullback F s) (x' : T ⟶ pullback F' s)
    (hfst : x' ≫ pullback.fst F' s ≫ rs = x ≫ pullback.fst F s)
    (hsnd : x' ≫ pullback.snd F' s = x ≫ pullback.snd F s) (τ : T)
    (hnil : ∀ m ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk ((pullback.fst F s) (x τ))), IsNilpotent m) :
    Module.length ((pullback F s).presheaf.stalk (x τ)) ((pullback F s).presheaf.stalk (x τ)) =
      Module.length (X.presheaf.stalk ((pullback.fst F s) (x τ)))
          (X.presheaf.stalk ((pullback.fst F s) (x τ))) *
        Module.length ((pullback F' s).presheaf.stalk (x' τ)) ((pullback F' s).presheaf.stalk (x' τ)) := by
  subst hF
  haveI : Flat (pullback.fst F s) := inferInstance
  rw [length_stalk_of_flat (pullback.fst F s) (x τ)]
  refine congrArg _ ?_
  have hκ : x' ≫ (pullbackRightPullbackFstIso F s rs).inv ≫ pullback.snd rs (pullback.fst F s) = x := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, ← pullback.condition,
        pullbackRightPullbackFstIso_inv_fst_assoc, hfst]
    · rw [Category.assoc, Category.assoc, pullbackRightPullbackFstIso_inv_snd_snd, hsnd]
  have hsndpt : (pullback.snd rs (pullback.fst F s)) ((pullbackRightPullbackFstIso F s rs).inv (x' τ)) =
      x τ := congrArg (fun q : T ⟶ pullback F s => q τ) hκ
  have hpt0 : (pullbackRightPullbackFstIso F s rs).hom ((pullbackRightPullbackFstIso F s rs).inv (x' τ)) =
      x' τ := by
    change ((pullbackRightPullbackFstIso F s rs).inv ≫ (pullbackRightPullbackFstIso F s rs).hom) (x' τ) = x' τ
    rw [Iso.inv_hom_id]
    rfl
  have h1 := length_stalk_openImm (pullbackRightPullbackFstIso F s rs).hom
    ((pullbackRightPullbackFstIso F s rs).inv (x' τ))
  rw [hpt0] at h1
  have h2 := length_stalk_pullback_reduced rs (pullback.fst F s)
    ((pullbackRightPullbackFstIso F s rs).inv (x' τ)) (by rw [hsndpt]; exact hnil)
  rw [hsndpt] at h2
  exact (h1.trans h2).symm

/-- At the geometric generic point, fibre lengths of a non-reduced curve are $d$ times those of its reduction -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {X Y Q P : Scheme.{0}} (u : X ⟶ Y) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y]
    (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p] (h : j ≫ p = u ≫ jY)
    [IrreducibleSpace X] (d : ℕ) (hd : ∀ i, genericMultiplicity X i = d)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (η : Spec (.of Ω) ⟶ Y) (hη : η default = genericPoint Y)
    (t : FibPt (j ≫ p) (η ≫ jY)) :
    let Z := pullback (j ≫ p) (η ≫ jY)
    let a := (geometricLift (j ≫ p) (η ≫ jY) t ≫ (pullbackSymmetry (η ≫ jY) (j ≫ p)).hom) default
    let Z' := pullback (reducedOpenMap j ≫ reductionInclusion Q ≫ p) (η ≫ jY)
    let a' := (geometricLift (reducedOpenMap j ≫ reductionInclusion Q ≫ p) (η ≫ jY)
      (reducedFibPtEquiv j p (η ≫ jY) t) ≫
        (pullbackSymmetry (η ≫ jY) (reducedOpenMap j ≫ reductionInclusion Q ≫ p)).hom) default
    (Module.length (Z.presheaf.stalk a) (Z.presheaf.stalk a)).toNat =
      d * (Module.length (Z'.presheaf.stalk a') (Z'.presheaf.stalk a')).toNat := by
  haveI : AlgebraicGeometry.IsReduced Y := AlgebraicGeometry.isReduced_of_smooth_of_field (jY ≫ pY)
  haveI : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  haveI : Subsingleton ↥(Spec (CommRingCat.of Ω)) := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
  haveI : Flat η := flat_of_isField_stalk η fun pt => by
    have hpt : pt = default := Subsingleton.elim _ _
    rw [hpt, hη]
    exact Field.toIsField Y.functionField
  haveI : Flat (η ≫ jY) := inferInstance
  haveI : AlgebraicGeometry.IsReduced (reduction Q) := isReduced_reduction Q
  haveI : AlgebraicGeometry.IsReduced (reducedOpen j) := isReduced_of_isOpenImmersion (reducedOpenMap j)
  haveI : IsClosedImmersion (reducedSourceMap j) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst j (reductionInclusion Q)))

  have huξ : u (genericPoint X) = genericPoint Y := by
    obtain ⟨x1, hx1, hux1⟩ := Flat.generalizingMap u (genericPoint_specializes (u (genericPoint X)))
    rw [← hux1, (hx1.antisymm (genericPoint_specializes x1)).eq]
  obtain ⟨xa, hxa⟩ : ∃ xa : Spec (CommRingCat.of Ω) ⟶ pullback (j ≫ p) (η ≫ jY),
      xa = geometricLift (j ≫ p) (η ≫ jY) t ≫ (pullbackSymmetry (η ≫ jY) (j ≫ p)).hom := ⟨_, rfl⟩
  obtain ⟨xa', hxa'⟩ : ∃ xa' : Spec (CommRingCat.of Ω) ⟶
        pullback (reducedOpenMap j ≫ reductionInclusion Q ≫ p) (η ≫ jY),
      xa' = geometricLift (reducedOpenMap j ≫ reductionInclusion Q ≫ p) (η ≫ jY)
          (reducedFibPtEquiv j p (η ≫ jY) t) ≫
        (pullbackSymmetry (η ≫ jY) (reducedOpenMap j ≫ reductionInclusion Q ≫ p)).hom := ⟨_, rfl⟩

  have hga : (pullback.fst (j ≫ p) (η ≫ jY)) (xa default) = genericPoint X := by
    refine eq_genericPoint_of_locallyQuasiFinite u _ ?_
    rw [huξ]
    refine jY.isOpenEmbedding.injective ?_
    have hc : pullback.fst (j ≫ p) (η ≫ jY) ≫ u ≫ jY = pullback.snd (j ≫ p) (η ≫ jY) ≫ η ≫ jY := by
      rw [← h]
      exact pullback.condition
    have hc' := congrArg (fun q : pullback (j ≫ p) (η ≫ jY) ⟶ P => q (xa default)) hc
    have hpt : (pullback.snd (j ≫ p) (η ≫ jY)) (xa default) = default := Subsingleton.elim _ _
    calc jY (u ((pullback.fst (j ≫ p) (η ≫ jY)) (xa default)))
        = jY (η ((pullback.snd (j ≫ p) (η ≫ jY)) (xa default))) := hc'
      _ = jY (genericPoint Y) := by rw [hpt, hη]
  have hF : reducedSourceMap j ≫ j ≫ p = reducedOpenMap j ≫ reductionInclusion Q ≫ p := by
    rw [← Category.assoc, pullback.condition, Category.assoc]
  have ht' : (reducedFibPtEquiv j p (η ≫ jY) t).val ≫ reducedSourceMap j = t.val :=
    congrArg Subtype.val ((reducedFibPtEquiv j p (η ≫ jY)).symm_apply_apply t)
  have hfst : xa' ≫ pullback.fst (reducedOpenMap j ≫ reductionInclusion Q ≫ p) (η ≫ jY) ≫
      reducedSourceMap j = xa ≫ pullback.fst (j ≫ p) (η ≫ jY) := by
    rw [hxa, hxa', Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_fst_assoc,
      pullbackSymmetry_hom_comp_fst, ← Category.assoc, geometricLift_snd, geometricLift_snd, ht']
  have hsnd : xa' ≫ pullback.snd (reducedOpenMap j ≫ reductionInclusion Q ≫ p) (η ≫ jY) =
      xa ≫ pullback.snd (j ≫ p) (η ≫ jY) := by
    rw [hxa, hxa', Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_snd,
      pullbackSymmetry_hom_comp_snd]
    exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  have hnilgen : ∀ y : X, y = genericPoint X →
      ∀ m ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y), IsNilpotent m := by
    rintro _ rfl
    exact maximalIdeal_generic_nilpotent X
  have hAgen : ∀ y : X, y = genericPoint X →
      (Module.length (X.presheaf.stalk y) (X.presheaf.stalk y)).toNat = d := by
    rintro _ rfl
    exact hd ⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; rfl⟩
  have key := length_fibre_reduction (j ≫ p) (η ≫ jY) (reducedSourceMap j)
    (reducedOpenMap j ≫ reductionInclusion Q ≫ p) hF xa xa' hfst hsnd default (hnilgen _ hga)
  have h3 := congrArg ENat.toNat key
  rw [ENat.toNat_mul, hAgen _ hga] at h3
  subst hxa hxa'
  intro Z a Z' a'
  exact h3

end WeilConjectures.CurveTrace.Nonreduced
end

end
