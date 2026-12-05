-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.dualAt_const_of_lam
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:52:38.299821+00:00
-- url     : https://prove2.me/submissions/45d2d339-9e18-4778-aed7-f9074737feb1

import Mathlib
import Theorems.hex_89.hex_91.Thm_WeilConjectures_PoincareDuality_dualAt_of_iso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.dualAt_const_of_lam`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Hc

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

lemma hcMap_comp {F G H : SmallEtaleAbelianSheaf (openCompl i).toScheme} (f : F ⟶ G) (g : G ⟶ H)
    (r : ℕ) : hcMap i (f ≫ g) r = (hcMap i g r).comp (hcMap i f r) := by
  ext x
  show x.comp (Ext.mk₀ ((shriek (jCompl i)).map (f ≫ g))) (add_zero r) =
    (x.comp (Ext.mk₀ ((shriek (jCompl i)).map f)) (add_zero r)).comp
      (Ext.mk₀ ((shriek (jCompl i)).map g)) (add_zero r)
  rw [CategoryTheory.Functor.map_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]

end Hc

section Dual

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

lemma dualMap_natural {F G : SmallEtaleAbelianSheaf (openCompl i).toScheme} (p : F ⟶ G)
    (r s : ℕ) (h : r + s = 2 * d) (y : Ext G (qSh ℓ (openCompl i).toScheme) s) :
    dualMap ℓ i d Tr F r s h ((Ext.mk₀ p).comp y (zero_add s)) =
      (dualMap ℓ i d Tr G r s h y).comp (hcMap i p r) := by
  ext x
  show Tr (x.comp (((Ext.mk₀ p).comp y (zero_add s)).mapExactFunctor (shriek (jCompl i))) h) =
    Tr ((x.comp (Ext.mk₀ ((shriek (jCompl i)).map p)) (add_zero r)).comp
      (y.mapExactFunctor (shriek (jCompl i))) h)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc _ _ _ (add_zero r) (zero_add s) (by omega)]

end Dual

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Generic

lemma ext_mk₀_sum {C : Type*} [Category* C] [Abelian C] [HasExt C] {X Y : C} {ι : Type*}
    (s : Finset ι) (g : ι → (X ⟶ Y)) :
    Ext.mk₀ (∑ j ∈ s, g j) = ∑ j ∈ s, Ext.mk₀ (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ext.mk₀_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Ext.mk₀_add, ih]

lemma ext_sum_comp {C : Type*} [Category* C] [Abelian C] [HasExt C] {X Y Z : C} {ι : Type*}
    (s : Finset ι) (α : ι → Ext X Y 0) {n : ℕ} (y : Ext Y Z n) :
    (∑ j ∈ s, α j).comp y (zero_add n) = ∑ j ∈ s, (α j).comp y (zero_add n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Ext.add_comp, ih]

lemma ext_comp_sum {C : Type*} [Category* C] [Abelian C] [HasExt C] {X Y Z : C} {ι : Type*}
    (s : Finset ι) {n : ℕ} (x : Ext X Y n) (β : ι → Ext Y Z 0) :
    x.comp (∑ j ∈ s, β j) (add_zero n) = ∑ j ∈ s, x.comp (β j) (add_zero n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Ext.comp_add, ih]

end Generic

section Dual

lemma dualAt_of_isZero {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    {F : SmallEtaleAbelianSheaf (openCompl i).toScheme} (hF : IsZero F) (s : ℕ) :
    ∀ r (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr F r s h) := by
  have hS : IsZero ((shriek (jCompl i)).obj F) := (shriek (jCompl i)).map_isZero hF
  intro r h
  have h1 : ∀ y : Ext F (qSh ℓ (openCompl i).toScheme) s, y = 0 := fun y => by
    rw [← Ext.mk₀_id_comp y, hF.eq_of_src (𝟙 F) 0, Ext.mk₀_zero, Ext.zero_comp]
  have h2 : ∀ x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r, x = 0 := fun x => by
    rw [← Ext.comp_mk₀_id x, hS.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.comp_zero]
  refine ⟨fun a b _ => (h1 a).trans (h1 b).symm, fun β => ⟨0, ?_⟩⟩
  ext x
  rw [h2 x, map_zero, map_zero]

theorem dualAt_biproduct {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → SmallEtaleAbelianSheaf (openCompl i).toScheme)
    (s : ℕ) (hf : ∀ j, ∀ r (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr (f j) r s h)) :
    ∀ r (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr (⨁ f) r s h) := by
  have : (shriek (jCompl i)).Additive := Functor.additive_of_preserves_binary_products _
  intro r h
  have hb := fun j => hf j r h
  have htot : ∑ j, biproduct.π f j ≫ biproduct.ι f j = 𝟙 (⨁ f) := biproduct.total
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    have hj : ∀ j, (Ext.mk₀ (biproduct.ι f j)).comp y (zero_add s) = 0 := fun j =>
      (hb j).1 (by rw [dualMap_natural, hy, AddMonoidHom.zero_comp, map_zero])
    calc y = (Ext.mk₀ (𝟙 (⨁ f))).comp y (zero_add s) := (Ext.mk₀_id_comp y).symm
      _ = ∑ j, (Ext.mk₀ (biproduct.π f j)).comp
            ((Ext.mk₀ (biproduct.ι f j)).comp y (zero_add s)) (zero_add s) := by
          rw [← htot, ext_mk₀_sum, ext_sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc (Ext.mk₀ (biproduct.π f j))
            (Ext.mk₀ (biproduct.ι f j)) y (zero_add 0) (zero_add s) (zero_add s)]
      _ = 0 := by simp [hj]
  · intro β
    choose yj hyj using fun j => (hb j).2 (β.comp (hcMap i (biproduct.ι f j) r))
    refine ⟨∑ j, (Ext.mk₀ (biproduct.π f j)).comp (yj j) (zero_add s), ?_⟩
    rw [map_sum]
    ext x
    simp only [AddMonoidHom.finset_sum_apply, dualMap_natural, hyj, AddMonoidHom.comp_apply]
    rw [← map_sum β]
    congr 1
    have hx : ∀ j, hcMap i (biproduct.ι f j) r (hcMap i (biproduct.π f j) r x) =
        x.comp (Ext.mk₀ ((shriek (jCompl i)).map (biproduct.π f j ≫ biproduct.ι f j)))
          (add_zero r) := by
      intro j
      rw [← AddMonoidHom.comp_apply, ← hcMap_comp]
      rfl
    simp only [hx]
    rw [← ext_comp_sum, ← ext_mk₀_sum, ← CategoryTheory.Functor.map_sum, htot,
      CategoryTheory.Functor.map_id, Ext.comp_mk₀_id]

/-- Duality for constant coefficients from duality for Λ_ν -/
theorem _root_.solution {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    (d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ) (s : ℕ)
    (hLam : ∀ ν, ∀ r (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr (const (openCompl i).toScheme (Lam.{0} ℓ ν)) r s h))
    (A : Ab.{1}) [Finite (ToType A)] {N : ℕ} (hA : (ℓ ^ N) • 𝟙 A = 0) :
    ∀ r (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr (const (openCompl i).toScheme A) r s h) := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨eA⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (ToType A)
  let Aj : ι → Ab.{1} := fun j => AddCommGrpCat.of (ULift.{1} (ZMod (p j ^ e j)))
  let eAb : A ≅ ⨁ Aj :=
    AddEquiv.toAddCommGrpIso (eA.trans ((DirectSum.linearEquivFunOnFintype ℤ ι
        (fun j => ZMod (p j ^ e j))).toAddEquiv.trans
      (AddEquiv.piCongrRight fun j => AddEquiv.ulift.symm))) ≪≫
      (AddCommGrpCat.biproductIsoPi Aj).symm
  let e2 : const (openCompl i).toScheme A ≅ ⨁ fun j => const (openCompl i).toScheme (Aj j) :=
    (constantSheaf _ _).mapIso eAb ≪≫ (constantSheaf _ _).mapBiproduct Aj
  refine dualAt_of_iso ℓ i d Tr e2 s (dualAt_biproduct ℓ i d Tr _ s fun j => ?_)
  by_cases hej : e j = 0
  · have hsub : Subsingleton (ToType (Aj j)) := by
      change Subsingleton (ULift.{1} (ZMod (p j ^ e j)))
      rw [hej, pow_zero]
      infer_instance
    have hz : IsZero (Aj j) := AddCommGrpCat.isZero_of_subsingleton _
    exact dualAt_of_isZero ℓ i d Tr ((constantSheaf _ _).map_isZero hz) s
  · obtain ⟨ν, hν⟩ := Nat.exists_eq_succ_of_ne_zero hej

    have hpj : p j = ℓ := by
      let x : ToType A := eA.symm (DirectSum.of (fun j => ZMod (p j ^ e j)) j 1)
      have hx : (ℓ ^ N) • x = 0 := by
        have h := congrArg (fun φ : A ⟶ A => φ x) hA
        simpa using h
      have h1 := congrArg (fun z => DirectSum.component ℤ ι (fun j => ZMod (p j ^ e j)) j (eA z)) hx
      simp only [map_nsmul, map_zero, x, AddEquiv.apply_symm_apply] at h1
      change (ℓ ^ N) • (DirectSum.of (fun j => ZMod (p j ^ e j)) j 1) j = 0 at h1
      rw [DirectSum.of_eq_same, nsmul_eq_mul, mul_one] at h1
      have hdvd : p j ^ e j ∣ ℓ ^ N := (ZMod.natCast_eq_zero_iff _ _).1 (by exact_mod_cast h1)
      have hpl : p j ∣ ℓ ^ N := (dvd_pow_self (p j) hej).trans hdvd
      exact (Nat.prime_dvd_prime_iff_eq (hp j) (Fact.out : ℓ.Prime)).1
        ((hp j).dvd_of_dvd_pow hpl)
    have iso : Aj j ≅ Lam.{0} ℓ ν :=
      AddEquiv.toAddCommGrpIso (AddEquiv.ulift.trans
        ((ZMod.ringEquivCongr (by rw [hν, hpj])).toAddEquiv.trans AddEquiv.ulift.symm))
    exact dualAt_of_iso ℓ i d Tr ((constantSheaf _ _).mapIso iso) s (hLam ν)

end Dual

section Curve

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

end Curve

end WeilConjectures.PoincareDuality
end

end
