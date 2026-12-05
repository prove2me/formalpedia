-- Prove2me | solution 1 for WeilConjectures.Etale.compactEtaleAug_eq_zero_of_restriction_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:37:25.127446+00:00
-- url     : https://prove2.me/submissions/6409b98e-10cd-431c-ae10-1136be7b44b9

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs
import Theorems.hex_c9.hex_19.Thm_WeilConjectures_Etale_EtaleTransposition_compactPairing_etaleRestrict_transpose
import Theorems.hex_f7.hex_16.Thm_WeilConjectures_Etale_exists_qlzl_character_ne_zero
import Theorems.hex_b7.hex_b8.Thm_WeilConjectures_Etale_extQEquiv_pullbackExt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.compactEtaleAug_eq_zero_of_restriction_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)

namespace WeilConjectures.Etale.RSCoef5

universe w v u

private theorem ext_conj_natIso {C D : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    [EnoughInjectives C] [Category.{v} D] [Abelian D] [HasExt.{w} D]
    (F G : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (σ : F ≅ G)
    {A B : C} {A' B' : D} (eA : G.obj A ≅ A') (eB : G.obj B ≅ B') {s : ℕ} (x : Ext A B s) :
    (Ext.mk₀ eA.inv).comp ((x.mapExactFunctor G).comp (Ext.mk₀ eB.hom) (add_zero s)) (zero_add s) =
      (Ext.mk₀ (eA.inv ≫ σ.inv.app A)).comp
        ((x.mapExactFunctor F).comp (Ext.mk₀ (σ.hom.app B ≫ eB.hom)) (add_zero s)) (zero_add s) := by
  rw [← WeilConjectures.Etale.mapExactFunctor_natIso F G σ x]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc]

end WeilConjectures.Etale.RSCoef5

open WeilConjectures.Etale.EtaleTransposition WeilConjectures.Etale.RSCoef5 in
open WeilConjectures WeilConjectures.Etale in

/-- Vanishing of compactly supported transition maps from vanishing of restrictions, by duality -/
theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    {U : Scheme.{0}} (u : U ⟶ (openCompl i).toScheme) [Etale u] (ν d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    (hD : TraceDuality ℓ i d Tr (const (openCompl i).toScheme (Lam.{0} ℓ ν)))
    {r s : ℕ} (h : r + s = 2 * d)
    (hE : ∀ z : Hfin ℓ (openCompl i).toScheme ν s, pullbackFin ℓ u ν s z = 0)
    (y : SmallEtaleCohomology Xb
      ((shriek (jCompl i)).obj ((shriek u).obj (const U (Lam.{0} ℓ ν)))) r) :
    Sheaf.H.map ((shriek (jCompl i)).map (etaleAug u (Lam.{0} ℓ ν))) r y = 0 := by
  classical
  let W := (openCompl i).toScheme
  let a := jCompl i
  let Λ := Lam.{0} ℓ ν

  let m : SmallEtaleCohomology Xb ((shriek a).obj ((shriek u).obj (const U Λ))) r →+
      SmallEtaleCohomology Xb ((shriek a).obj (const W Λ)) r :=
    Sheaf.H.map ((shriek a).map (etaleAug u Λ)) r

  have hkill : (ℓ ^ (ν + 1)) • 𝟙 ((shriek a).obj (const W Λ)) = 0 := by
    have hΛ : (ℓ ^ (ν + 1)) • 𝟙 Λ = 0 := by
      ext ⟨x⟩
      simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddCommGrpCat.hom_zero]
      apply ULift.ext
      change (ℓ ^ (ν + 1)) • (x : ZMod (ℓ ^ (ν + 1))) = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_nsmul,
      ← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_nsmul, hΛ,
      CategoryTheory.Functor.map_zero, CategoryTheory.Functor.map_zero]
  have hsmul : ∀ (N : ℕ) (z : SmallEtaleCohomology Xb ((shriek a).obj (const W Λ)) r),
      Sheaf.H.map (N • 𝟙 ((shriek a).obj (const W Λ))) r z = N • z := by
    intro N z
    induction N with
    | zero => simp [Sheaf.H.map_apply, Ext.mk₀_zero]
    | succ N ih => rw [succ_nsmul, Sheaf.H.map_add_apply, ih, Sheaf.H.map_id_apply, succ_nsmul]
  have htors : (ℓ ^ (ν + 1)) • m y = 0 := by
    rw [← hsmul, hkill]
    simp [Sheaf.H.map_apply, Ext.mk₀_zero]

  have hres : ∀ x : Ext (const W Λ) (qSh ℓ W) s, etaleRestrictExt ℓ u x = 0 := by
    intro x
    have hp : pullbackExt u Λ (qAb ℓ) s x = 0 := by
      apply (extQEquiv ℓ U ν s).injective
      rw [WeilConjectures.Etale.extQEquiv_pullbackExt, hE, map_zero]
    let eiso : (const U Λ) ≅ (restr u).obj (const W Λ) :=
      (constIso u Λ).symm ≪≫ ((restrIsoPullback u).app (const W Λ)).symm
    have hrel : pullbackExt u Λ (qAb ℓ) s x =
        (Ext.mk₀ eiso.hom).comp (etaleRestrictExt ℓ u x) (zero_add s) := by
      have := ext_conj_natIso (restr u) (smallEtalePullback u) (restrIsoPullback u)
        (constIso u Λ) (constIso u (qAb ℓ)) x
      simpa only [pullbackExt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, etaleRestrictExt, qRestrIso,
        eiso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Ext.comp_assoc_of_third_deg_zero,
        Ext.mk₀_comp_mk₀, Category.assoc] using this
    have h0 := congrArg (fun t => (Ext.mk₀ eiso.inv).comp t (zero_add s)) (hrel.symm.trans hp)
    simpa only [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] using h0

  let y' : SmallEtaleCohomology Xb ((shriek (u ≫ a)).obj ((restr u).obj (const W Λ))) r :=
    Sheaf.H.map ((shriekCompIso u a).inv.app ((restr u).obj (const W Λ))) r
      (Sheaf.H.map ((shriek a).map ((shriek u).map
        ((restrIsoPullback u).app (const W Λ) ≪≫ constIso u Λ).inv)) r y)
  have hm : m y = compactEtaleTrace a u (const W Λ) r y' := by
    simp only [m, y', compactEtaleTrace, etaleShriekTrace, AddMonoidHom.comp_apply,
      ← Sheaf.H.map_comp_apply, Category.assoc, Iso.inv_hom_id_app_assoc]
    congr 1
    simp only [etaleAug, CategoryTheory.Functor.map_comp]
    rfl

  by_contra hne
  obtain ⟨χ, hχ⟩ := WeilConjectures.Etale.exists_qlzl_character_ne_zero ℓ (m y) (ν + 1) htors hne
  obtain ⟨x, hx⟩ := (hD r s h).2 χ
  apply hχ
  rw [← hx]
  change compactPairing ℓ a h Tr x (m y) = 0
  rw [hm, ← compactPairing_etaleRestrict_transpose, hres x]
  simp [compactPairing, Ext.mapExactFunctor_zero]
end

end
