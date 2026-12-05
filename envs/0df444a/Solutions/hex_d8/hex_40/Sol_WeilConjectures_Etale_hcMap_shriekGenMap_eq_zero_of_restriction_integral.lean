-- Prove2me | solution 1 for WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_restriction_integral
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:52:26.870392+00:00
-- url     : https://prove2.me/submissions/62cf3982-55b2-4556-91a7-7f899b8a85cb

import Mathlib
import Theorems.hex_d0.hex_40.Thm_WeilConjectures_PoincareDuality_TraceFK_etaleAug_comp
import Theorems.hex_a6.hex_9b.Thm_WeilConjectures_PoincareDuality_hcMap_transport_of_finite
import Theorems.hex_da.hex_99.Thm_WeilConjectures_Etale_compactEtaleAug_eq_zero_of_restriction_eq_zero
import Theorems.hex_46.hex_5f.Thm_WeilConjectures_Etale_curve_traceDuality_constLam
import Theorems.hex_71.hex_d9.Thm_WeilConjectures_Etale_exists_compactification_of_integral_affine
import Theorems.hex_b3.hex_c6.Thm_WeilConjectures_Etale_hcMap_shriekGenMap_eq_zero_of_etaleAug

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_restriction_integral`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Zero

variable {C : Type*} [Category C] [Abelian C] [HasExt C]

lemma comp_mk₀_comp {Z A B B' : C} {n : ℕ} (x : Ext Z A n) (a : A ⟶ B) (b : B ⟶ B') :
    x.comp (Ext.mk₀ (a ≫ b)) (add_zero n) =
      (x.comp (Ext.mk₀ a) (add_zero n)).comp (Ext.mk₀ b) (add_zero n) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

lemma comp_mk₀_eq_zero_iff {Z A A' B B' : C} (α : A ≅ A') (p : A' ⟶ B') (β : B' ≅ B)
    (n : ℕ) :
    (∀ x : Ext Z A n, x.comp (Ext.mk₀ (α.hom ≫ p ≫ β.hom)) (add_zero n) = 0) ↔
      ∀ y : Ext Z A' n, y.comp (Ext.mk₀ p) (add_zero n) = 0 := by
  constructor
  · intro H y
    have h1 := H (y.comp (Ext.mk₀ α.inv) (add_zero n))
    rw [comp_mk₀_comp, comp_mk₀_comp, ← comp_mk₀_comp (a := α.inv), Iso.inv_hom_id,
      Ext.comp_mk₀_id] at h1
    have h2 := congrArg (fun z ↦ z.comp (Ext.mk₀ β.inv) (add_zero n)) h1
    simp only [Ext.zero_comp] at h2
    rwa [← comp_mk₀_comp, Iso.hom_inv_id, Ext.comp_mk₀_id] at h2
  · intro H x
    rw [comp_mk₀_comp, comp_mk₀_comp, H, Ext.zero_comp]

end Zero

end WeilConjectures.PoincareDuality
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

open WeilConjectures.PoincareDuality.TraceFK (etaleAug genTransition etaleAug_comp)

namespace WeilConjectures.Etale.RSE3i

private def restrIsoOfEq' {A B : Scheme.{0}} {e f : A ⟶ B} [AlgebraicGeometry.Etale e]
    [AlgebraicGeometry.Etale f] (h : e = f) : restr e ≅ restr f := by
  subst h
  exact Iso.refl _

theorem isIso_etaleAug_of_isIso {V U : Scheme.{0}} (e : V ⟶ U) [IsIso e] (A : Ab.{1}) :
    IsIso (etaleAug e A) := by
  let ψ : U ⟶ V := inv e
  let eta : 𝟭 (SmallEtaleAbelianSheaf U) ≅ restr e ⋙ restr ψ :=
    (restrIdIso U).symm ≪≫ restrIsoOfEq' (IsIso.inv_hom_id e).symm ≪≫ restrCompIso ψ e
  let eps : restr ψ ⋙ restr e ≅ 𝟭 (SmallEtaleAbelianSheaf V) :=
    (restrCompIso e ψ).symm ≪≫ restrIsoOfEq' (IsIso.hom_inv_id e) ≪≫ restrIdIso _
  have : (restr e).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (restr e) (restr ψ) eta eps).isEquivalence_functor
  have : IsIso (shriekAdj e).counit := (shriekAdj e).counit_isIso_of_R_fully_faithful
  unfold etaleAug
  infer_instance

end WeilConjectures.Etale.RSE3i

open WeilConjectures.Etale.RSE3i in
open WeilConjectures WeilConjectures.Etale in

/-- Vanishing of compactly supported generator maps in degrees below two, integral case -/
theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) [IsProper g] (i : Zc ⟶ Xb) [IsClosedImmersion i]
    [SmoothOfRelativeDimension 1 (jCompl i ≫ g)] {V W : Scheme.{0}} [IsIntegral V] [IsAffine V]
    (j : V ⟶ (openCompl i).toScheme) [AlgebraicGeometry.Etale j] (h : W ⟶ V)
    [AlgebraicGeometry.Etale h] (ν : ℕ)
    (hE : ∀ s, 1 ≤ s → s ≤ 2 → ∀ z : Hfin ℓ V ν s, pullbackFin ℓ h ν s z = 0) :
    ∀ q < 2, hcMap i (shriekGenMap ℓ j h ν) q = 0 := by
  intro q hq
  obtain ⟨C, d, hC, hd, hs, D, iD, hiD, hDf, e, he, f, hf, heq⟩ :=
    WeilConjectures.Etale.exists_compactification_of_integral_affine g i j

  obtain ⟨Tr, hTr⟩ := WeilConjectures.Etale.curve_traceDuality_constLam ℓ d iD hℓ

  have hE' : ∀ z : Hfin ℓ (openCompl iD).toScheme ν (2 - q), pullbackFin ℓ (h ≫ e) ν (2 - q) z = 0 := by
    intro z
    exact (pullbackH_comp e h (Lam.{0} ℓ ν) (2 - q) z).trans
      (hE (2 - q) (by omega) (by omega) (pullbackFin ℓ e ν (2 - q) z))

  have h5 := fun y => WeilConjectures.Etale.compactEtaleAug_eq_zero_of_restriction_eq_zero ℓ iD
    (h ≫ e) ν 1 Tr (hTr ν) (r := q) (s := 2 - q) (by omega) hE' y

  have hiso := isIso_etaleAug_of_isIso e (Lam.{0} ℓ ν)
  have hdec : (shriek (jCompl iD)).map (etaleAug (h ≫ e) (Lam.{0} ℓ ν)) =
      ((shriek (jCompl iD)).mapIso ((shriekCompIso h e).app _)).hom ≫
        (shriek (jCompl iD)).map ((shriek e).map (etaleAug h (Lam.{0} ℓ ν))) ≫
          ((shriek (jCompl iD)).mapIso (asIso (etaleAug e (Lam.{0} ℓ ν)))).hom := by
    rw [← etaleAug_comp h e]
    simp only [genTransition, CategoryTheory.Functor.mapIso_hom, Iso.app_hom, asIso_hom,
      CategoryTheory.Functor.map_comp, Category.assoc]
  have hC' : ∀ x : SmallEtaleCohomology C ((shriek (jCompl iD)).obj ((shriek e).obj
      ((shriek h).obj (const W (Lam.{0} ℓ ν))))) q,
      x.comp (Ext.mk₀ ((shriek (jCompl iD)).map ((shriek e).map (etaleAug h (Lam.{0} ℓ ν)))))
        (add_zero q) = 0 := by
    refine (comp_mk₀_eq_zero_iff ((shriek (jCompl iD)).mapIso ((shriekCompIso h e).app _)) _
      ((shriek (jCompl iD)).mapIso (asIso (etaleAug e (Lam.{0} ℓ ν)))) q).1 (fun y => ?_)
    rw [← hdec]
    exact h5 y

  have hCV := WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_etaleAug ℓ iD e h ν q hC'
  have hX := hcMap_transport_of_finite ℓ i j (𝟙 V) iD e f (by rw [Category.id_comp]; exact heq)
    h ν q hCV
  have key : ∀ (j' : V ⟶ (openCompl i).toScheme) [AlgebraicGeometry.Etale j'], j' = j →
      hcMap i (shriekGenMap ℓ j' h ν) q = 0 → hcMap i (shriekGenMap ℓ j h ν) q = 0 := by
    intro j' _ hj H
    subst hj
    exact H
  exact key (𝟙 V ≫ j) (Category.id_comp j) hX
end

end
