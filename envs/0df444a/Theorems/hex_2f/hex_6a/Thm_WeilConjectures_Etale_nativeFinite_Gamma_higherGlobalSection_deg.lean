-- Prove2me | Theorems.hex_2f.hex_6a.Thm_WeilConjectures_Etale_nativeFinite_Gamma_higherGlobalSection_deg
-- name    : WeilConjectures.Etale.nativeFinite_Gamma_higherGlobalSection_deg
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:14:33.466006+00:00
-- url     : https://prove2.me/theorems/2f6ad5c8-f9e5-5fb2-9acf-aea118549ad6
-- title:
--   Reading $\Gamma$ on global section classes in degree $n+1$
-- statement:
--   For finite $p$, $F$ with injective resolution $R$ and $z\in H^{n+1}(P,F)$, the comparison $\Gamma$ applied to the global section class of $z$ for $qp$ is the global section class of `HFiniteEquiv`$(p)^{-1}z$ for $q$.
--   `HFiniteEquiv f` is the identification $H^n(X,F)\cong H^n(Y,f_*F)$ for a finite morphism $f:X\to Y$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.4, p. 215; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.55.2 (tag 03QP), p. 83 (cohomology along a finite morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_37.hex_53.Def_WeilConjectures_Etale_NativeFiniteGammaHigherGlobalSectionDegDefs

attribute [local instance] WeilConjectures.Etale.preservesInjectivePushforwardNativeFiniteGammaGlobalSection

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)

open WeilConjectures.PoincareDuality.TraceFK
universe u v w
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.nativeFinite_Gamma_higherGlobalSection_deg
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) (n : ℕ) (z : F.H (n + 1)) :
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
    let δ := γ ≫ G.mapCochainComplexPlus.map d.inv
    let tH := (pushHomologyExtendNatIsoReadback H (n + 1)).app R.cocomplex
    let tG := (pushHomologyExtendNatIsoReadback G (n + 1)).app J.cocomplex
    let Γ := tH.inv ≫ homologyMap δ.hom ((n + 1 : ℕ) : ℤ) ≫ tG.hom
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    Γ.hom.app (op (topEtale S))
      ((higherDirectImageIsoHomology (p ≫ q) R n).hom.hom.app (op (topEtale S))
        (higherGlobalSection (p ≫ q) (n + 1) (extPrecompIso eP F (n + 1) z))) =
    (higherDirectImageIsoHomology q J n).hom.hom.app (op (topEtale S))
      (higherGlobalSection q (n + 1)
        (extPrecompIso eQ (Pp.obj F) (n + 1) ((HFiniteEquiv p F (n + 1)).symm z))) := by sorry
