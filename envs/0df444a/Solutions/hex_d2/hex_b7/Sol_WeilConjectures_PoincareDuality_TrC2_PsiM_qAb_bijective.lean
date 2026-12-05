-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TrC2.PsiM_qAb_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:46:31.169268+00:00
-- url     : https://prove2.me/submissions/a4a84d11-aeb4-408d-8b4b-da7364224681

import Mathlib
import Definitions.hex_5a.hex_0b.Def_WeilConjectures_PoincareDuality_CurveDualityAuxHeavy
import Definitions.hex_3d.hex_08.Def_WeilConjectures_PoincareDuality_CurveTraceAuxHeavy2
import Theorems.hex_0d.hex_91.Thm_WeilConjectures_Etale_exists_compatible_roots
import Theorems.hex_58.hex_7d.Thm_WeilConjectures_PoincareDuality_CurveDu_H_map_shriek_iotaQ_injective
import Theorems.hex_b7.hex_f9.Thm_WeilConjectures_PoincareDuality_FinPush_hcPushEquiv_comp
import Theorems.hex_b6.hex_6f.Thm_WeilConjectures_PoincareDuality_TrC2_PsiM_lam_surjective
import Theorems.hex_3e.hex_b2.Thm_WeilConjectures_PoincareDuality_TrC2_bijective_of_levels
import Theorems.hex_ca.hex_b8.Thm_WeilConjectures_PoincareDuality_TrC2_kap_natural
import Theorems.hex_8d.hex_88.Thm_WeilConjectures_PoincareDuality_curve_trace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TrC2.PsiM_qAb_bijective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.TrC2

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FinPush WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Transport

variable {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] (f : X'' ⟶ X) [IsFinite f]
  [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]

lemma epsM_natural {M M' : Ab.{1}} (g : M ⟶ M') :
    (smallEtalePushforward (pullback.fst (jCompl i) f)).map
        ((constantSheaf (smallEtaleSiteTopology (pullback (jCompl i) f)) Ab.{1}).map g) ≫
        epsM i f M' =
      epsM i f M ≫ (constantSheaf (smallEtaleSiteTopology (openCompl i).toScheme) Ab.{1}).map g := by
  unfold epsM
  rw [← Functor.map_comp_assoc, kap_natural, Functor.map_comp]
  simp only [Category.assoc]
  congr 1
  exact (pushAdj (pullback.fst (jCompl i) f) (ShriekFin.shriekIsoPushforward _)).counit.naturality
    ((constantSheaf (smallEtaleSiteTopology (openCompl i).toScheme) Ab.{1}).map g)

lemma muM_natural {M M' : Ab.{1}} (g : M ⟶ M') :
    (Tφ i f).map ((constantSheaf (smallEtaleSiteTopology (pullback (jCompl i) f)) Ab.{1}).map g) ≫
        muM i f M' =
      muM i f M ≫ (constantSheaf (smallEtaleSiteTopology
        (openCompl (pullback.fst f i)).toScheme) Ab.{1}).map g := by
  have hn := (smallEtalePullbackConstantIso (phiOpen i f).inv).hom.naturality g
  simp only [Functor.comp_map] at hn
  exact hn

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

private lemma hIso_square {Y : Scheme.{0}}
    {A B C E : SmallEtaleAbelianSheaf Y} (e : A ≅ B) (e' : C ≅ E)
    (a : A ⟶ C) (b : B ⟶ E) (ha : a ≫ e'.hom = e.hom ≫ b) (n : ℕ) (x : A.H n) :
    hIso e' n (Sheaf.H.map a n x) = Sheaf.H.map b n (hIso e n x) := by
  rw [hIso_apply, hIso_apply, ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, ha]

private lemma hcPushEquiv_map {A B : SmallEtaleAbelianSheaf (pullback (jCompl i) f)}
    (a : A ⟶ B) (n : ℕ) (x) :
    hcPushEquiv i f B n (Sheaf.H.map ((shriek (jCompl i)).map
      ((smallEtalePushforward (pullback.fst (jCompl i) f)).map a)) n x) =
    Sheaf.H.map ((shriek (pullback.snd (jCompl i) f)).map a) n (hcPushEquiv i f A n x) := by
  simpa only [Sheaf.H.map_apply, Ext.mapExactFunctor_mk₀] using
    (hcPushEquiv_comp i f x (Ext.mk₀ a) (add_zero n))

private lemma hcOpenEquiv_map {A B : SmallEtaleAbelianSheaf (pullback (jCompl i) f)}
    (a : A ⟶ B) (n : ℕ) (x) :
    hcOpenEquiv i f B n (Sheaf.H.map ((shriek (pullback.snd (jCompl i) f)).map a) n x) =
    Sheaf.H.map ((shriek (jCompl (pullback.fst f i))).map ((Tφ i f).map a)) n
      (hcOpenEquiv i f A n x) :=
  hIso_square ((sigmaOpen i f).app A) ((sigmaOpen i f).app B) _ _
    ((sigmaOpen i f).hom.naturality a) n x

private lemma muM_hIso_map {M M' : Ab.{1}} (g : M ⟶ M') (n : ℕ) (x) :
    hIso (asIso ((shriek (jCompl (pullback.fst f i))).map (muM i f M'))) n
      (Sheaf.H.map ((shriek (jCompl (pullback.fst f i))).map ((Tφ i f).map
        ((constantSheaf (smallEtaleSiteTopology (pullback (jCompl i) f)) Ab.{1}).map g))) n x) =
    Sheaf.H.map ((shriek (jCompl (pullback.fst f i))).map ((constantSheaf (smallEtaleSiteTopology
      (openCompl (pullback.fst f i)).toScheme) Ab.{1}).map g)) n
      (hIso (asIso ((shriek (jCompl (pullback.fst f i))).map (muM i f M))) n x) := by
  apply hIso_square
  simp only [asIso_hom, ← Functor.map_comp, muM_natural]

lemma PhiM_natural {M M' : Ab.{1}} (g : M ⟶ M') (n : ℕ) (y) :
    PhiM i f M' n (Sheaf.H.map ((shriek (jCompl i)).map ((smallEtalePushforward
      (pullback.fst (jCompl i) f)).map ((constantSheaf (smallEtaleSiteTopology
        (pullback (jCompl i) f)) Ab.{1}).map g))) n y) =
    Sheaf.H.map ((shriek (jCompl (pullback.fst f i))).map ((constantSheaf (smallEtaleSiteTopology
      (openCompl (pullback.fst f i)).toScheme) Ab.{1}).map g)) n (PhiM i f M n y) := by
  simp only [PhiM, AddEquiv.trans_apply]
  rw [hcPushEquiv_map, hcOpenEquiv_map, muM_hIso_map]

lemma PsiM_natural {M M' : Ab.{1}} (g : M ⟶ M') (n : ℕ) (x) :
    PsiM i f M' n (Sheaf.H.map ((shriek (jCompl (pullback.fst f i))).map ((constantSheaf
      (smallEtaleSiteTopology (openCompl (pullback.fst f i)).toScheme) Ab.{1}).map g)) n x) =
    Sheaf.H.map ((shriek (jCompl i)).map ((constantSheaf (smallEtaleSiteTopology
      (openCompl i).toScheme) Ab.{1}).map g)) n (PsiM i f M n x) := by
  obtain ⟨y, rfl⟩ := (PhiM i f M n).surjective x
  rw [← PhiM_natural]
  simp only [PsiM, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]
  rw [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    epsM_natural]

end Transport

section C2

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

include c in

/-- The trace of a finite étale cover is bijective on $H^2_c(-,\mathbb Q_\ell/\mathbb Z_\ell)$ -/
theorem _root_.solution (hℓ : (ℓ : K) ≠ 0)
    (Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ)
    {X'' : Scheme.{0}} [IsIntegral X''] (c'' : X'' ⟶ Spec (.of K)) [IsProper c'']
    [SmoothOfRelativeDimension 1 c''] (f : X'' ⟶ Cb) [IsFinite f] (hfc : f ≫ c = c'')
    [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]
    [Surjective (pullback.fst (jCompl i) f)] :
    Function.Bijective (PsiM i f (qAb ℓ) 2) := by
  haveI : IsFinite (pullback.fst f i ≫ c'') := by
    rw [← hfc, ← Category.assoc, pullback.condition, Category.assoc]
    infer_instance
  obtain ⟨ζ, hζ, hζℓ⟩ := exists_compatible_roots K hℓ
  obtain ⟨eA''⟩ := (curve_trace ℓ c'' (pullback.fst f i) hℓ).1
  let e'' : ∀ ν, SmallEtaleCohomology X'' ((shriek (jCompl (pullback.fst f i))).obj
      (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν))) 2 ≃+ ZMod (ℓ ^ (ν + 1)) :=
    fun ν => (CurveDu.eA c'' (pullback.fst f i) (Lam.{0} ℓ ν)).trans (CurveTr.eH c'' hℓ hζ ν)
  let e : ∀ ν, SmallEtaleCohomology Cb ((shriek (jCompl i)).obj
      (const (openCompl i).toScheme (Lam.{0} ℓ ν))) 2 ≃+ ZMod (ℓ ^ (ν + 1)) :=
    fun ν => (CurveDu.eA c i (Lam.{0} ℓ ν)).trans (CurveTr.eH c hℓ hζ ν)
  have hcard : ∀ {B : Type 1} [AddCommGroup B] (ν : ℕ), (B ≃+ ZMod (ℓ ^ (ν + 1))) →
      Nat.card B = ℓ ^ (ν + 1) := fun ν eB => by
    rw [Nat.card_congr eB.toEquiv, Nat.card_zmod]
  have hkill : ∀ {B : Type 1} [AddCommGroup B] (ν : ℕ), (B ≃+ ZMod (ℓ ^ (ν + 1))) →
      ∀ b : B, ℓ ^ (ν + 1) • b = 0 := fun ν eB b => eB.injective (by
    rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  exact bijective_of_levels ℓ (PsiM i f (qAb ℓ) 2) eA'' Tr _ _
    (fun ν => Sheaf.H.map ((shriek (jCompl (pullback.fst f i))).map
      (CurveDu.ιX ℓ (openCompl (pullback.fst f i)).toScheme ν)) 2)
    (fun ν => Sheaf.H.map ((shriek (jCompl i)).map (CurveDu.ιX ℓ (openCompl i).toScheme ν)) 2)
    (fun ν => PsiM i f (Lam.{0} ℓ ν) 2)
    (fun ν => CurveDu.H_map_shriek_iotaQ_injective ℓ c'' (pullback.fst f i) hℓ ν)
    (fun ν => CurveDu.H_map_shriek_iotaQ_injective ℓ c i hℓ ν)
    (fun ν => hcard ν (e'' ν)) (fun ν => hcard ν (e ν))
    (fun ν => hkill ν (e'' ν)) (fun ν => hkill ν (e ν))
    (fun ν => PsiM_lam_surjective ℓ c i hℓ f ν)
    (fun ν b => PsiM_natural i f (iotaQ ℓ ν) 2 b)

end C2

end WeilConjectures.PoincareDuality.TrC2
end

end
