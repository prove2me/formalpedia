-- Prove2me | Theorems.hex_01.hex_59.Thm_WeilConjectures_TraceFormula_Glue_isZero_pullbackPlus_rightDerived_of_vanishOver
-- name    : WeilConjectures.TraceFormula.Glue.isZero_pullbackPlus_rightDerived_of_vanishOver
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:06:37.248575+00:00
-- url     : https://prove2.me/theorems/015966c1-bbc7-53cd-8d2a-f681d7285b5e
-- title:
--   Derived pushforward vanishes over a closed subset
-- statement:
--   Let $k$ be perfect, $g:X\to Y$ locally projective over $k$ and $i_Z:Z\to Y$ a closed immersion. If $M$ in $D^+$ of $\mathbb Z/n$-sheaves on $X$ has all cohomology sheaves (as abelian sheaves) satisfying `VanishOver g iZ`, then $i_Z^*Rg_*M$ is zero.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of higher direct images along a proper morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_af.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanish

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Glue
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open FiniteFields.Etale Opposite Abelian ZeroObject
open WeilConjectures.Etale
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable (n : ℕ) [NeZero n]
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

theorem WeilConjectures.TraceFormula.Glue.isZero_pullbackPlus_rightDerived_of_vanishOver {k : Type} [Field k] [PerfectField k]
    {X Y Z : Scheme.{0}} (g : X ⟶ Y) (hg : LocallyProjective k g) (iZ : Z ⟶ Y)
    (M : DerivedCategory.Plus (Sheaves X n))
    (hM : ∀ i : ℤ, VanishOver g iZ ((forgetFunctor X n).obj
      ((DerivedCategory.homologyFunctor (Sheaves X n) i).obj (DerivedCategory.Plus.ι.obj M)))) :
    IsZero ((pullbackPlus n iZ).obj ((CoefficientFibre.coefficientPushforward n g).rightDerivedFunctorPlus.obj M)) := by sorry
