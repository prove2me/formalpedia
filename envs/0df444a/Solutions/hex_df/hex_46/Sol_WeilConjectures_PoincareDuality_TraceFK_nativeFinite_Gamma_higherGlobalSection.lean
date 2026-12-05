-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.nativeFinite_Gamma_higherGlobalSection
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:23:52.855156+00:00
-- url     : https://prove2.me/submissions/9fb3a522-b160-4992-ab4b-4038d1d5fc5e

import Mathlib
import Definitions.hex_6b.hex_8e.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteGammaGlobalSection
import Theorems.hex_40.hex_d8.Thm_WeilConjectures_PoincareDuality_TraceFK_HFiniteEquiv_symm_extMk
import Theorems.hex_26.hex_64.Thm_WeilConjectures_PoincareDuality_TraceFK_higherGlobalSection_extMk_cocycle
import Theorems.hex_1b.hex_0d.Thm_WeilConjectures_PoincareDuality_TraceFK_nativeFinite_Gamma_cocycle_action

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.nativeFinite_Gamma_higherGlobalSection`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesInjectivePushforwardNativeFiniteGammaGlobalSection

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)
namespace WeilConjectures.PoincareDuality.TraceFK

universe u v w

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Composition with a finite pushforward on global classes -/
theorem _root_.solution
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) (z : F.H 2) :
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
    let δ := γ ≫ G.mapCochainComplexPlus.map d.inv
    let tH := (pushHomologyExtendNatIsoReadback H 2).app R.cocomplex
    let tG := (pushHomologyExtendNatIsoReadback G 2).app J.cocomplex
    let Γ := tH.inv ≫ homologyMap δ.hom 2 ≫ tG.hom
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    Γ.hom.app (op (topEtale S))
      ((higherDirectImageIsoHomology (p ≫ q) R 1).hom.hom.app (op (topEtale S))
        (higherGlobalSection (p ≫ q) 2 (extPrecompIso eP F 2 z))) =
    (higherDirectImageIsoHomology q J 1).hom.hom.app (op (topEtale S))
      (higherGlobalSection q 2
        (extPrecompIso eQ (Pp.obj F) 2 ((HFiniteEquiv p F 2).symm z))) := by
  intro Pp G H LR J d γ δ tH tG Γ eP eQ
  obtain ⟨c, hc, rfl⟩ := R.extMk_surjective z 3 rfl
  let v : const Q (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ J.cocomplex.X 2 :=
    betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c
  have hv : v ≫ J.cocomplex.d 2 3 = 0 := by
    change (betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c) ≫
      Pp.map (R.cocomplex.d 2 3) = 0
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, hc,
      Functor.map_zero, comp_zero]
  have hf := HFiniteEquiv_symm_extMk p R c 3 rfl hc
  change (HFiniteEquiv p F 2).symm (R.extMk c 3 rfl hc) = J.extMk v 3 rfl hv at hf
  let U := op (topEtale S)
  let aP := (freeSheafFunctor (smallEtaleSiteTopology P)).mapIso
    ((bcTopIsTerminal (p ≫ q)).uniqueUpToIso (termIsTerminal P))
  let aQ := (freeSheafFunctor (smallEtaleSiteTopology Q)).mapIso
    ((bcTopIsTerminal q).uniqueUpToIso (termIsTerminal Q))
  let cS := aP.hom ≫ eP.hom ≫ c
  have hcS : cS ≫ R.cocomplex.d 2 3 = 0 := by
    simp only [cS, Category.assoc, hc, comp_zero]
  let cT := aQ.hom ≫ eQ.hom ≫ v
  have hcT : cT ≫ J.cocomplex.d 2 3 = 0 := by
    simp only [cT, Category.assoc, hv, comp_zero]
  let hP := higherDirectImageIsoHomology (p ≫ q) R 1
  let hQ := higherDirectImageIsoHomology q J 1
  have hs := higherGlobalSection_extMk_cocycle (p ≫ q) R 1 c hc
  change hP.hom.hom.app U
      (higherGlobalSection (p ≫ q) 2 (extPrecompIso eP F 2 (R.extMk c 3 rfl hc))) =
    cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) R 1 cS hcS at hs
  have ht := higherGlobalSection_extMk_cocycle q J 1 v hv
  change hQ.hom.hom.app U
      (higherGlobalSection q 2 (extPrecompIso eQ (Pp.obj F) 2 (J.extMk v 3 rfl hv))) =
    cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange q) J 1 cT hcT at ht
  have hΓc := nativeFinite_Gamma_cocycle_action p q R c hc
  change Γ.hom.app U
      (cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) R 1 cS hcS) =
    cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange q) J 1 cT hcT at hΓc
  calc
    _ = Γ.hom.app U
        (cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) R 1 cS hcS) :=
      congrArg (Γ.hom.app U) hs
    _ = cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange q) J 1 cT hcT := hΓc
    _ = hQ.hom.hom.app U
        (higherGlobalSection q 2 (extPrecompIso eQ (Pp.obj F) 2 (J.extMk v 3 rfl hv))) := ht.symm
    _ = _ := congrArg
      (fun x ↦ hQ.hom.hom.app U
        (higherGlobalSection q 2 (extPrecompIso eQ (Pp.obj F) 2 x))) hf.symm

end WeilConjectures.PoincareDuality.TraceFK
end

end
