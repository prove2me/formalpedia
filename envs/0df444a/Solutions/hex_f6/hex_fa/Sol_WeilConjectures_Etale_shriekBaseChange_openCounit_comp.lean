-- Prove2me | solution 1 for WeilConjectures.Etale.shriekBaseChange_openCounit_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:46:26.746505+00:00
-- url     : https://prove2.me/submissions/1e42a13a-5124-4d32-bfde-ee1bce2edb4a

import Mathlib
import Theorems.hex_c7.hex_0e.Thm_WeilConjectures_Etale_shriekCartesianIso_paste_vert
import Theorems.hex_84.hex_e7.Thm_WeilConjectures_Etale_shriekCompIso_id_left
import Theorems.hex_80.hex_5c.Thm_WeilConjectures_Etale_openCounitConst_pullback_self

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekBaseChange_openCounit_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

local notation "PB" => smallEtalePullback

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma rt_transport {U P U' P' : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (i : P' ⟶ P) (u : U' ⟶ U)
    (j₁ j₂ : U' ⟶ P') [IsOpenImmersion j₁] [IsOpenImmersion j₂] (e : j₁ = j₂)
    (h₁ : IsPullback u j₁ j i) (h₂ : IsPullback u j₂ j i) (F : SmallEtaleAbelianSheaf U) :
    (shriekCartesianIso j i u j₂ h₂).hom.app F =
      (shriekCartesianIso j i u j₁ h₁).hom.app F ≫ eqToHom (by subst e; rfl) := by
  subst e
  simp

/-- Base change of the composite model $\sigma'\circ k$ through the counit -/
theorem _root_.solution {W X P P' : Scheme.{0}} (σ' : W ⟶ X) [IsOpenImmersion σ'] (k : X ⟶ P) [IsOpenImmersion k]
    (k' : W ⟶ P') [IsOpenImmersion k'] (v : P' ⟶ P) (hJσ : IsPullback σ' k' k v)
    (hJ' : IsPullback (𝟙 W) k' (σ' ≫ k) v) (Λ : Ab.{1}) :
    (PB v).map ((shriekCompIso σ' k).hom.app (const W Λ) ≫ (shriek k).map ((openCounitConst σ').app Λ)) ≫
        (shriekCartesianIso k v σ' k' hJσ).hom.app (const X Λ) ≫ (shriek k').map (constIso σ' Λ).hom =
      (shriekCartesianIso (σ' ≫ k) v (𝟙 W) k' hJ').hom.app (const W Λ) ≫
        (shriek k').map (constIso (𝟙 W) Λ).hom := by
  have hj : IsPullback (𝟙 W) (𝟙 W) σ' σ' := IsKernelPair.id_of_mono σ'
  rw [rt_transport (σ' ≫ k) v (𝟙 W) (𝟙 W ≫ k') k' (Category.id_comp k') (hj.paste_vert hJσ) hJ']
  have pv := congr_app (shriekCartesianIso_paste_vert hj hJσ) (const W Λ)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerLeft_app, Category.id_comp, Category.comp_id] at pv
  have il := congr_app (shriekCompIso_id_left k') ((PB (𝟙 W)).obj (const W Λ))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app, Category.comp_id,
    eqToHom_app] at il
  have nat := (shriekCartesianIso k v σ' k' hJσ).hom.naturality ((openCounitConst σ').app Λ)
  simp only [Functor.comp_map] at nat
  rw [pv]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% nat]
  have il' : (shriekCompIso (𝟙 W) k').inv.app ((PB (𝟙 W)).obj (const W Λ)) ≫
      eqToHom (by simp only [Category.id_comp, Functor.id_obj]) =
        (shriek k').map ((shriekIdIso W).hom.app ((PB (𝟙 W)).obj (const W Λ))) := by
    erw [Category.comp_id] at il
    rw [← cancel_epi ((shriekCompIso (𝟙 W) k').hom.app _), Iso.hom_inv_id_app_assoc, il]
  congr 2
  rw [reassoc_of% il']
  simp only [← Functor.map_comp]
  rw [WeilConjectures.Etale.openCounitConst_pullback_self σ' hj Λ]

end WeilConjectures.Etale
end

end
