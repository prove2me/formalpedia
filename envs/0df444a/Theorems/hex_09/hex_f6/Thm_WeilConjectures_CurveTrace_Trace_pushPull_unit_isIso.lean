-- Prove2me | Theorems.hex_09.hex_f6.Thm_WeilConjectures_CurveTrace_Trace_pushPull_unit_isIso
-- name    : WeilConjectures.CurveTrace.Trace.pushPull_unit_isIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:26:00.947154+00:00
-- url     : https://prove2.me/theorems/09f6d2fd-9ba8-500a-a3fe-d0b39890e44c
-- title:
--   Pullback along an automorphism of a pushed acyclic resolution computes derived sections
-- statement:
--   Let $g:Y'\to Y$ be finite and $\sigma$ an automorphism of $Y$ (universe $0$). For a bounded-below complex of $\mathbb Z/n$-module sheaves on $Y'$ with acyclic underlying terms, $\sigma^{*}g_*$ of it computes derived global sections on $Y$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
import Definitions.hex_2a.hex_23.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforward

open WeilConjectures WeilConjectures.CurveTrace
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat
variable [IsFinite g]

theorem WeilConjectures.CurveTrace.Trace.pushPull_unit_isIso (σ : Y ⟶ Y) [IsIso σ] (K' : CochainComplex.Plus (Sheaves Y' n)) (a : ℤ)
    [K'.obj.IsStrictlyGE a]
    (hK : ∀ q, IsExtAcyclic (Godement.integralSheaf Y') ((forgetFunctor Y' n).obj (K'.obj.X q))) :
    IsIso ((nativeSections Y n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj ((coefficientPullback n σ).mapCochainComplexPlus.obj
        ((CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.obj K')))) := by sorry
