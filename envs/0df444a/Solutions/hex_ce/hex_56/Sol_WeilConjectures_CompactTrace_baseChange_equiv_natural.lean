-- Prove2me | solution 1 for WeilConjectures.CompactTrace.baseChange_equiv_natural
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:07.311364+00:00
-- url     : https://prove2.me/submissions/0e47f681-bf49-4c17-ab80-ec11046a2b9c

import Mathlib
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison
import Definitions.hex_bd.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGeometric

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CompactTrace.baseChange_equiv_natural`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.HigherDirectImage.Sp (tP)
open WeilConjectures.P1Proper.ElemFib (extTopEquiv)

namespace WeilConjectures.CompactTrace.RSBCnat

theorem cohomology_to_stalk_bijective {Omega : Type} [Field Omega] [IsSepClosed Omega]
    {Y : Scheme.{0}} (c : Y ⟶ Spec (.of Omega)) (q : ℕ) (F : SmallEtaleAbelianSheaf Y) :
    Function.Bijective (cohomologyToStalk c q F) := by
  have := WeilConjectures.PoincareDuality.TraceFK.isIso_germ_topEtale_id (K := Omega)
    ((higherDirectImage c q).obj F).obj
  exact (ConcreteCategory.bijective_of_isIso
    ((Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).toPresheafFiber (topEtale _)
      (tP (𝟙 (Spec (.of Omega)))) ((higherDirectImage c q).obj F).obj)).comp
    ((WeilConjectures.PoincareDuality.TraceFK.bijective_higherGlobalSection_sepClosed c q F).comp
      (extTopEquiv F q).symm.bijective)

theorem cohomology_to_stalk_natural {Omega : Type} [Field Omega] [IsSepClosed Omega]
    {Y : Scheme.{0}} (c : Y ⟶ Spec (.of Omega)) (q : ℕ) {F G : SmallEtaleAbelianSheaf Y}
    (a : F ⟶ G) (x : F.H q) :
    (Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).sheafFiber.map
        ((higherDirectImage c q).map a) (cohomologyToStalk c q F x) =
      cohomologyToStalk c q G (Sheaf.H.map a q x) := by
  have hn := (Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).toPresheafFiber_naturality_apply
    ((higherDirectImage c q).map a).hom (topEtale _) (tP (𝟙 (Spec (.of Omega))))
    (WeilConjectures.PoincareDuality.TraceFK.higherGlobalSectionHom c q F
      ((extTopEquiv F q).symm x))
  have he : (extTopEquiv G q).symm (Sheaf.H.map a q x) =
      ((extTopEquiv F q).symm x).comp (Ext.mk₀ a) (add_zero q) := by
    change (Ext.mk₀ _).comp (x.comp (Ext.mk₀ a) (add_zero q)) (zero_add q) = _
    exact (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add q)).symm
  exact hn.trans (congrArg
    (fun v => (Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).toPresheafFiber (topEtale _)
      (tP (𝟙 (Spec (.of Omega)))) ((higherDirectImage c q).obj G).obj v)
    ((WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_coefficient c q a
      ((extTopEquiv F q).symm x)).trans
      (congrArg (WeilConjectures.PoincareDuality.TraceFK.higherGlobalSectionHom c q G) he.symm)))

end WeilConjectures.CompactTrace.RSBCnat

open WeilConjectures.CompactTrace.RSBCnat in
open WeilConjectures WeilConjectures.CompactTrace in

/-- Characterized fibre isomorphisms are natural in the coefficient -/
theorem _root_.solution {P S : Scheme.{0}} (f : P ⟶ S)
    {Omega : Type} [Field Omega] [IsSepClosed Omega] (s : Spec (.of Omega) ⟶ S) (q : ℕ)
    {F₁ F₂ : SmallEtaleAbelianSheaf P} (φ : F₁ ⟶ F₂)
    {G₁ G₂ : SmallEtaleAbelianSheaf (pullback f s)}
    (ι₁ : (smallEtalePullback (pullback.fst f s)).obj F₁ ≅ G₁)
    (ι₂ : (smallEtalePullback (pullback.fst f s)).obj F₂ ≅ G₂) (φs : G₁ ⟶ G₂)
    (hsq : (smallEtalePullback (pullback.fst f s)).map φ ≫ ι₂.hom = ι₁.hom ≫ φs)
    (e₁ : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj F₁)) ≃+
      SmallEtaleCohomology (pullback f s) G₁ q)
    (e₂ : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj F₂)) ≃+
      SmallEtaleCohomology (pullback f s) G₂ q)
    (h₁ : ∀ y, WeilConjectures.CompactTrace.cohomologyToStalk (pullback.snd f s) q _
      (Sheaf.H.map ι₁.inv q (e₁ y)) = WeilConjectures.CompactTrace.stalkBaseChange f s q F₁ y)
    (h₂ : ∀ y, WeilConjectures.CompactTrace.cohomologyToStalk (pullback.snd f s) q _
      (Sheaf.H.map ι₂.inv q (e₂ y)) = WeilConjectures.CompactTrace.stalkBaseChange f s q F₂ y) :
    ∀ y, e₂ (((Scheme.pointSmallEtale s).sheafFiber.map ((higherDirectImage f q).map φ)).hom y) =
      Sheaf.H.map φs q (e₁ y) := by
  intro y
  have hH : Function.Injective (Sheaf.H.map ι₂.inv q) := by
    intro a b hab
    have := congrArg (Sheaf.H.map ι₂.hom q) hab
    rwa [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, ι₂.inv_hom_id, Sheaf.H.map_id_apply,
      Sheaf.H.map_id_apply] at this
  apply hH
  apply (cohomology_to_stalk_bijective (pullback.snd f s) q _).1
  rw [h₂]

  have hnat := ConcreteCategory.congr_hom
    ((WeilConjectures.CompactTrace.stalkBaseChangeNat f s q).naturality φ) y
  simp only [Functor.comp_map, ConcreteCategory.comp_apply] at hnat
  refine hnat.trans ?_
  rw [← h₁, cohomology_to_stalk_natural, ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply]
  have hm : ι₁.inv ≫ (smallEtalePullback (pullback.fst f s)).map φ = φs ≫ ι₂.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hsq, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [hm]
end

end
