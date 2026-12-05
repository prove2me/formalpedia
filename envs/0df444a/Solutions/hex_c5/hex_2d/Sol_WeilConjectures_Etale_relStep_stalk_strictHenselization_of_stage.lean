-- Prove2me | solution 1 for WeilConjectures.Etale.relStep_stalk_strictHenselization_of_stage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:54:07.131262+00:00
-- url     : https://prove2.me/submissions/7c21c983-0658-4870-a73a-9b66a9715319

import Mathlib
import Theorems.hex_2e.hex_30.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_stage
import Theorems.hex_84.hex_fb.Thm_WeilConjectures_Etale_relStep_stalk_geomPt_of_algPt
import Theorems.hex_6e.hex_dc.Thm_WeilConjectures_Etale_stalk_higher_shriekGenMap_eq_zero_of_stage

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relStep_stalk_strictHenselization_of_stage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib

open WeilConjectures.Etale.ShStalk in
open WeilConjectures WeilConjectures.Etale in

/-- Vanishing at a stage gives vanishing of stalks over the strict henselization -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {B : Type}
    [CommRing B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {W₀ : Scheme.{0}}
    (j₀ : W₀ ⟶ W) [AlgebraicGeometry.Etale j₀] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of B)) (l : I₀ s) (q ν : ℕ) (x : Spec (OSh s))
    {iP : bcP D (algebraMap B (OSh s)) ⟶ bcP D (WeilConjectures.Etale.RSL.phi s l)}
    {iW : bcW D e (algebraMap B (OSh s)) ⟶ bcW D e (WeilConjectures.Etale.RSL.phi s l)}
    {iW₀ : bcW₀ D e j₀ (algebraMap B (OSh s)) ⟶ bcW₀ D e j₀ (WeilConjectures.Etale.RSL.phi s l)}
    (hP : IsPullback iP (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s)))))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s l))))
      (Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.psi s l).hom)))
    (hJ : IsPullback iW (bcE D e (algebraMap B (OSh s))) (bcE D e (WeilConjectures.Etale.RSL.phi s l)) iP)
    (hAq : IsPullback iW₀ (bcJ₀ D e j₀ (algebraMap B (OSh s)))
      (bcJ₀ D e j₀ (WeilConjectures.Etale.RSL.phi s l)) iW)
    {V U₂ : Scheme.{0}} (g : V ⟶ bcW₀ D e j₀ (WeilConjectures.Etale.RSL.phi s l)) [AlgebraicGeometry.Etale g]
    (j₂ : U₂ ⟶ bcW₀ D e j₀ (algebraMap B (OSh s))) [AlgebraicGeometry.Etale j₂] {x₂ : U₂ ⟶ V}
    (hH : IsPullback x₂ j₂ g iW₀)
    (H : (Scheme.pointSmallEtale (algPt (Spec (.of (OSh s))) x ≫
        Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.psi s l).hom))).sheafFiber.map
      ((RfShriek.higher (bcE D e (WeilConjectures.Etale.RSL.phi s l))
        (pullback.snd D.f (Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s l)))) q).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (WeilConjectures.Etale.RSL.phi s l)) g ν)) = 0) :
    (Scheme.pointSmallEtale (geomPt _ x)).sheafFiber.map
      ((bcHigher D e (algebraMap B (OSh s)) q).map
        (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) j₂ ν)) = 0 := by
  have : IsIso (higherShriekBaseChange (bcE D e (WeilConjectures.Etale.RSL.phi s l))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s l))))
      (bcE D e (algebraMap B (OSh s))) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s)))))
      hJ hP q) :=
    WeilConjectures.Etale.isIso_higherShriekBaseChange_stage D e s l q (bcE D e (algebraMap B (OSh s)))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))) hJ hP
  have Hs := WeilConjectures.Etale.stalk_higher_shriekGenMap_eq_zero_of_stage ℓ
    (bcE D e (WeilConjectures.Etale.RSL.phi s l))
    (pullback.snd D.f (Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s l))))
    (bcE D e (algebraMap B (OSh s))) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s)))))
    hJ hP q (bcJ₀ D e j₀ (WeilConjectures.Etale.RSL.phi s l)) (bcJ₀ D e j₀ (algebraMap B (OSh s))) g j₂ hAq hH ν
    (algPt (Spec (.of (OSh s))) x) H
  exact WeilConjectures.Etale.relStep_stalk_geomPt_of_algPt ℓ D e j₀ s q ν x j₂ Hs
end

end
