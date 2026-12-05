-- Prove2me | Theorems.hex_1b.hex_0d.Thm_WeilConjectures_PoincareDuality_TraceFK_nativeFinite_Gamma_cocycle_action
-- name    : WeilConjectures.PoincareDuality.TraceFK.nativeFinite_Gamma_cocycle_action
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:06:41.826494+00:00
-- url     : https://prove2.me/theorems/1b0d519c-34f4-5269-a458-51ef1424ad73
-- title:
--   Composition with a finite pushforward on degree-two cocycles
-- statement:
--   For $p:P\to Q$ finite and $q:Q\to S$, with an injective resolution $R$ of $F$ on $P$: the comparison of $R^2(q\circ p)_*$ with $R^2q_*\circ p_*$ sends the class of a degree-two cocycle of $R$ to the class of its pushforward.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_9d.hex_ee.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteGammaCocycle

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesInjectivePushforwardNativeFiniteGammaCocycle

theorem WeilConjectures.PoincareDuality.TraceFK.nativeFinite_Gamma_cocycle_action
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F)
    (c : const P (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ R.cocomplex.X 2)
    (hc : c ≫ R.cocomplex.d 2 3 = 0) :
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
    let w := γ ≫ G.mapCochainComplexPlus.map d.inv
    let tH := (pushHomologyExtendNatIsoReadback H 2).app R.cocomplex
    let tG := (pushHomologyExtendNatIsoReadback G 2).app J.cocomplex
    let Γ := tH.inv ≫ homologyMap w.hom 2 ≫ tG.hom
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    let aP := (freeSheafFunctor (smallEtaleSiteTopology P)).mapIso
      ((bcTopIsTerminal (p ≫ q)).uniqueUpToIso (termIsTerminal P))
    let aQ := (freeSheafFunctor (smallEtaleSiteTopology Q)).mapIso
      ((bcTopIsTerminal q).uniqueUpToIso (termIsTerminal Q))
    let cS := aP.hom ≫ eP.hom ≫ c
    let hcS : cS ≫ R.cocomplex.d 2 3 = 0 := by
      simp only [cS, Category.assoc, hc, comp_zero]
    let cQ := aQ.hom ≫ eQ.hom ≫ betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c
    let hcQ : cQ ≫ J.cocomplex.d 2 3 = 0 := by
      change (aQ.hom ≫ eQ.hom ≫ betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c) ≫
        Pp.map (R.cocomplex.d 2 3) = 0
      simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, hc,
        Functor.map_zero, comp_zero]
    Γ.hom.app (op (topEtale S))
      (cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) R 1 cS hcS) =
    cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange q) J 1 cQ hcQ := by sorry
