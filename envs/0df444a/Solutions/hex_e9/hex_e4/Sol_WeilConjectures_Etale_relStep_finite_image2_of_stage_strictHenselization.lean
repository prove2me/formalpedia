-- Prove2me | solution 1 for WeilConjectures.Etale.relStep_finite_image2_of_stage_strictHenselization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T02:58:38.117329+00:00
-- url     : https://prove2.me/submissions/b2eb8055-6ada-482f-a3b7-e8d18bee6b3a

import Mathlib
import Theorems.hex_6b.hex_17.Thm_WeilConjectures_Etale_finite_range_stalk_higher_shriekGenMap_of_stage
import Theorems.hex_2e.hex_30.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_stage

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relStep_finite_image2_of_stage_strictHenselization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale

theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ Spec (.of B)) (ν : ℕ) (x : Spec (OSh s))
    (l : I₀ s) (iP : bcP D (algebraMap B (OSh s)) ⟶ bcP D (RSL.phi s l))
    (iW : bcW D e (algebraMap B (OSh s)) ⟶ bcW D e (RSL.phi s l))
    (iW₀ : bcW₀ D e j₀ (algebraMap B (OSh s)) ⟶ bcW₀ D e j₀ (RSL.phi s l))
    (hP : IsPullback iP (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s)))))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) (Spec.map (RSL.psi s l)))
    (hJ : IsPullback iW (bcE D e (algebraMap B (OSh s))) (bcE D e (RSL.phi s l)) iP)
    (hI : IsPullback iW₀ (bcJ₀ D e j₀ (algebraMap B (OSh s))) (bcJ₀ D e j₀ (RSL.phi s l)) iW)
    {V : Scheme.{0}} (vJ : V ⟶ bcW₀ D e j₀ (RSL.phi s l)) [Etale vJ]
    (Hlat : Finite (Set.range ((Scheme.pointSmallEtale (algPt (Spec (OSh s)) x ≫ Spec.map (RSL.psi s l))).sheafFiber.map
        ((bcHigher D e (RSL.phi s l) 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s l)) vJ ν)))) ∧
      Nat.card (Set.range ((Scheme.pointSmallEtale (algPt (Spec (OSh s)) x ≫ Spec.map (RSL.psi s l))).sheafFiber.map
        ((bcHigher D e (RSL.phi s l) 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s l)) vJ ν)))) ≤ ℓ ^ (ν + 1)) :
    (Finite (Set.range ((Scheme.pointSmallEtale (algPt (Spec (OSh s)) x)).sheafFiber.map
        ((bcHigher D e (algebraMap B (OSh s)) 2).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) (pullback.snd vJ iW₀) ν)))) ∧
      Nat.card (Set.range ((Scheme.pointSmallEtale (algPt (Spec (OSh s)) x)).sheafFiber.map
        ((bcHigher D e (algebraMap B (OSh s)) 2).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) (pullback.snd vJ iW₀) ν)))) ≤ ℓ ^ (ν + 1)) := by
  have hk : IsPullback (pullback.fst vJ iW₀) (pullback.snd vJ iW₀) vJ iW₀ := IsPullback.of_hasPullback _ _
  have := isIso_higherShriekBaseChange_stage D e s l 2 (bcE D e (algebraMap B (OSh s)))
    (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))) hJ hP
  have Ht := finite_range_stalk_higher_shriekGenMap_of_stage ℓ (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) (bcE D e (algebraMap B (OSh s)))
    (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))) hJ hP 2 (bcJ₀ D e j₀ (RSL.phi s l)) (bcJ₀ D e j₀ (algebraMap B (OSh s)))
    vJ (pullback.snd vJ iW₀) hI hk ν (algPt (Spec (OSh s)) x) (ℓ ^ (ν + 1)) Hlat
  exact Ht

end WeilConjectures.Etale
end

end
