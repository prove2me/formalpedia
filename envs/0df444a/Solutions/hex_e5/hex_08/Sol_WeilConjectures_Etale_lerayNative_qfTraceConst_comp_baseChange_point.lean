-- Prove2me | solution 1 for WeilConjectures.Etale.lerayNative_qfTraceConst_comp_baseChange_point
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:27:40.409488+00:00
-- url     : https://prove2.me/submissions/c4cfc051-5468-4835-9e9a-8cdcee5ff01c

import Mathlib
import Theorems.hex_a2.hex_e4.Thm_WeilConjectures_Etale_higherShriekBaseChangeLevels_app
import Theorems.hex_94.hex_37.Thm_WeilConjectures_Etale_higherShriekBaseChange_naturality
import Theorems.hex_b3.hex_6d.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_baseChange
import Theorems.hex_ff.hex_2e.Thm_WeilConjectures_Etale_qfTraceConstLevels_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayNative_qfTraceConst_comp_baseChange_point`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem zp_abstract {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ]
    (V : 𝒞 ⥤ 𝒟) (R' : ℰ ⥤ 𝒟) {c0 c1 c2 c3 : 𝒞} {d0 d3 : 𝒟} {e0 e1 e2 e3 : ℰ}
    {E : c0 ⟶ c1} {Rτ : c1 ⟶ c2} {T : c2 ⟶ c3} {cS : V.obj c3 ⟶ d3}
    {a1 : V.obj c1 ⟶ R'.obj e0} {a2 : V.obj c2 ⟶ R'.obj e1}
    {La : e0 ⟶ e2} {vτ : e0 ⟶ e1} {cY : e1 ⟶ e3} {τ' : e2 ⟶ e3}
    {Lc : V.obj c0 ⟶ d0} {E' : d0 ⟶ R'.obj e2} {T' : R'.obj e3 ⟶ d3}
    (hE5 : V.map E ≫ a1 ≫ R'.map La = Lc ≫ E') (hNat : V.map Rτ ≫ a2 = a1 ≫ R'.map vτ)
    (hT : vτ ≫ cY = La ≫ τ') (hB7 : V.map T ≫ cS = (a2 ≫ R'.map cY) ≫ T') :
    V.map (E ≫ Rτ ≫ T) ≫ cS = Lc ≫ E' ≫ R'.map τ' ≫ T' := by
  have h2 : R'.map vτ ≫ R'.map cY = R'.map La ≫ R'.map τ' := by
    rw [← R'.map_comp, hT, R'.map_comp]
  rw [V.map_comp, V.map_comp]
  simp only [Category.assoc]
  rw [hB7]
  simp only [Category.assoc]
  rw [reassoc_of% hNat, reassoc_of% h2, reassoc_of% hE5]

private theorem zp_final {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ]
    (V : 𝒞 ⥤ 𝒟) (R' : ℰ ⥤ 𝒟) {c0 c1 c2 c3 : 𝒞} {d0 d3 : 𝒟} {e0 e1 e2 e3 : ℰ}
    {E : c0 ⟶ c1} {Rτ : c1 ⟶ c2} {T : c2 ⟶ c3} {cS : V.obj c3 ⟶ d3}
    {a1 : V.obj c1 ⟶ R'.obj e0} {a2 : V.obj c2 ⟶ R'.obj e1}
    {La : e0 ⟶ e2} {vτ : e0 ⟶ e1} {cY : e1 ⟶ e3} {τ' : e2 ⟶ e3}
    {Lc : V.obj c0 ⟶ d0} {E' : d0 ⟶ R'.obj e2} {T' : R'.obj e3 ⟶ d3}
    {S : c0 ⟶ c3} {Lc' : V.obj c0 ⟶ d0} {σ : d0 ⟶ d3}
    (hE5 : V.map E ≫ a1 ≫ R'.map La = Lc ≫ E') (hNat : V.map Rτ ≫ a2 = a1 ≫ R'.map vτ)
    (hT : vτ ≫ cY = La ≫ τ') (hB7 : V.map T ≫ cS = (a2 ≫ R'.map cY) ≫ T')
    (hK : E' ≫ R'.map τ' ≫ T' = σ) (hA : V.map S ≫ cS = Lc' ≫ σ) (hL : Lc = Lc') :
    V.map (E ≫ Rτ ≫ T) ≫ cS = V.map S ≫ cS := by
  rw [zp_abstract V R' hE5 hNat hT hB7, hK, hL, hA]

set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem zp_bcl_deg (ℓ : ℕ) [Fact ℓ.Prime] {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Y) [IsProper p] (j' : U' ⟶ P') [IsOpenImmersion j'] (p' : P' ⟶ Y') [IsProper p']
    {vX : U' ⟶ U} {vP : P' ⟶ P} {vY : Y' ⟶ Y} (hJ : IsPullback vX j' j vP) (hP : IsPullback vP p' p vY) (ν : ℕ) :
    ((higherShriekBaseChangeLevels ℓ j p j' p' hJ hP (2 * (0 + 0))).app ν :
        (CurveTr.Dsh ℓ U ⋙ RfShriek.higher j p (2 * (0 + 0)) ⋙ smallEtalePullback vY).obj ν ⟶
          (CurveTr.Dsh ℓ U' ⋙ RfShriek.higher j' p' (2 * (0 + 0))).obj ν) =
      (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP 0).app ν := rfl

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in

theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] (ℓ : ℕ) [Fact ℓ.Prime]
    {T : Scheme.{0}} (w : T ⟶ Spec (.of K)) [LocallyOfFiniteType w] [IsSeparated w] [IsLocallyNoetherian T]
    {X' X : Scheme.{0}}
    {b : X' ⟶ X} [Flat b] [LocallyOfFinitePresentation b] [LocallyQuasiFinite b]
    (m : Model b) [IsFinite m.p]
    {u : X ⟶ T} [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (a : Model u) [IsFinite a.p]
    {bu : X' ⟶ T} [Flat bu] [LocallyOfFinitePresentation bu] [LocallyQuasiFinite bu]
    (a' : Model bu) [IsFinite a'.p]
    [LocallyOfFiniteType (a'.p ≫ w)] [LocallyOfFiniteType (a.p ≫ w)]
    [TopologicalSpace.NoetherianSpace X'] [IsLocallyNoetherian X]
    (hp : LocallyProjective K a'.p) (hq : LocallyProjective K a.p) (hr : LocallyProjective K m.p)
    (h : a'.j ≫ a'.p = ((m.j ≫ m.p) ≫ a.j) ≫ a.p)
    (hd : ∀ s : T, topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {s}) ≤ (0 : ℕ))
    (he : ∀ y : X, topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(X, ⊤))) (hS : IsUnit (ℓ : Γ(T, ⊤))) (ν : ℕ) (x : Spec (.of K) ⟶ T)
    {X's Xs : Scheme.{0}}
    {bs : X's ⟶ Xs} [Flat bs] [LocallyOfFinitePresentation bs] [LocallyQuasiFinite bs]
    (ms : Model bs) [IsFinite ms.p]
    {us : Xs ⟶ Spec (.of K)} [Flat us] [LocallyOfFinitePresentation us] [LocallyQuasiFinite us]
    (as : Model us) [IsFinite as.p]
    {bus : X's ⟶ Spec (.of K)} [Flat bus] [LocallyOfFinitePresentation bus] [LocallyQuasiFinite bus]
    (a's : Model bus) [IsFinite a's.p]
    [LocallyOfFiniteType (a's.p ≫ 𝟙 (Spec (.of K)))] [LocallyOfFiniteType (as.p ≫ 𝟙 (Spec (.of K)))]
    [TopologicalSpace.NoetherianSpace X's] [IsLocallyNoetherian Xs]
    (hps : LocallyProjective K a's.p) (hqs : LocallyProjective K as.p) (hrs : LocallyProjective K ms.p)
    (hfib : a's.j ≫ a's.p = ((ms.j ≫ ms.p) ≫ as.j) ≫ as.p)
    (hds : ∀ s : Spec (.of K), topologicalKrullDim ↥((as.j ≫ as.p).base ⁻¹' {s}) ≤ (0 : ℕ))
    (hes : ∀ y : Xs, topologicalKrullDim ↥((ms.j ≫ ms.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hYs : IsUnit (ℓ : Γ(Xs, ⊤))) (hSs : IsUnit (ℓ : Γ(Spec (.of K), ⊤)))
    {vX' : X's ⟶ X'} {vX : Xs ⟶ X} {vM : ms.P ⟶ m.P} {vQ : as.P ⟶ a.P} {vP : a's.P ⟶ a'.P}
    (hI : IsPullback vX' ms.j m.j vM) (hR : IsPullback vM ms.p m.p vX)
    (hK' : IsPullback vX as.j a.j vQ) (hQ : IsPullback vQ as.p a.p x)
    (hJ : IsPullback vX' a's.j a'.j vP) (hP : IsPullback vP a's.p a'.p x)
    (hKx : (lerayNativeLevelsNatIso (𝟙 (Spec (.of K))) a's.j a's.p as.j as.p ms.j ms.p hps hqs hrs hfib 0 0 ℓ hds hes
        hYs hSs).hom.app ν ≫
      (RfShriek.higher as.j as.p (2 * 0)).map (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst ms) :
          CurveTr.Dsh ℓ X's ⋙ higher ms 0 ⟶ CurveTr.Dsh ℓ Xs).app ν) ≫
      (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst as) :
          CurveTr.Dsh ℓ Xs ⋙ higher as 0 ⟶ CurveTr.Dsh ℓ (Spec (.of K))).app ν) =
      (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a's) :
          CurveTr.Dsh ℓ X's ⋙ higher a's 0 ⟶ CurveTr.Dsh ℓ (Spec (.of K))).app ν)) :
    (smallEtalePullback x).map
      ((lerayNativeLevelsNatIso w a'.j a'.p a.j a.p m.j m.p hp hq hr h 0 0 ℓ hd he hY hS).hom.app ν ≫
        (RfShriek.higher a.j a.p (2 * 0)).map (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst m) :
          CurveTr.Dsh ℓ X' ⋙ higher m 0 ⟶ CurveTr.Dsh ℓ X).app ν) ≫
        (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a) :
          CurveTr.Dsh ℓ X ⋙ higher a 0 ⟶ CurveTr.Dsh ℓ T).app ν)) =
    (smallEtalePullback x).map (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a') :
          CurveTr.Dsh ℓ X' ⋙ higher a' 0 ⟶ CurveTr.Dsh ℓ T).app ν) := by
  have hE5 := lerayNativeLevelsNatIso_baseChange w (𝟙 (Spec (.of K))) hp hq hr h hps hqs hrs hfib
    hJ hP hK' hQ hI hR 0 0 ℓ hd hds he hes hY hYs hS hSs _ rfl _ rfl ν
  have hNat := higherShriekBaseChange_naturality a.j a.p as.j as.p hK' hQ (2 * 0) (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst m) :
          CurveTr.Dsh ℓ X' ⋙ higher m 0 ⟶ CurveTr.Dsh ℓ X).app ν)
  have hT := qfTraceConstLevels_baseChange ℓ m ms hI hR ν
  have hB7 := qfTraceConstLevels_baseChange ℓ a as hK' hQ ν
  rw [higherShriekBaseChangeLevels_app] at hB7
  have hA' := qfTraceConstLevels_baseChange ℓ a' a's hJ hP ν

  as_aux_lemma =>
    rw [← cancel_mono (constIso x ((CurveTr.Lseq ℓ).obj ν)).hom]
    exact zp_final (smallEtalePullback x) (RfShriek.higher as.j as.p (2 * 0)) hE5 hNat hT hB7 hKx hA'
      (zp_bcl_deg ℓ a'.j a'.p a's.j a's.p hJ hP ν)

end WeilConjectures.Etale
end

end
