-- Prove2me | Theorems.hex_1d.hex_5d.Thm_WeilConjectures_TraceFormula_Glue_RfShriekLambda_shriek_properPush_iso
-- name    : WeilConjectures.TraceFormula.Glue.RfShriekLambda_shriek_properPush_iso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:06:16.250681+00:00
-- url     : https://prove2.me/theorems/1d5d4ce0-bd6a-5764-b24b-b27f268ccccd
-- title:
--   Compactly supported pushforward through a proper compactification
-- statement:
--   Here `Sheaves Y n` is the category of étale sheaves of $\mathbb Z/n$-modules on $Y$. Let $k$ be perfect, $g:X\to Y$ proper and locally projective over $k$, $j_V:V\to Y$ and $j_P:P'\to X$ open immersions forming a pullback square with $\bar f':P'\to V$, and $j':U\to P'$ open. For every $K$ in $D^+$ of $\mathbb Z/n$-sheaves on $U$, $(j_V)_!$ `RfShriekΛ j' fbar'` $(K)\cong$ `RfShriekΛ (j' ≫ jP) g` $(K)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of higher direct images along a proper morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_ee.Def_WeilConjectures_TraceFormula_GlueDefs

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Glue
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (n : ℕ)
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat
variable [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

theorem WeilConjectures.TraceFormula.Glue.RfShriekLambda_shriek_properPush_iso {k : Type} [Field k] [PerfectField k]
    {U P' X V Y : Scheme.{0}}
    (jP : P' ⟶ X) [IsOpenImmersion jP] (fbar' : P' ⟶ V) (g : X ⟶ Y) [IsProper g]
    (hg : TraceFormula.Additivity.LocallyProjective k g) (jV : V ⟶ Y)
    [IsOpenImmersion jV] (hpb : IsPullback jP fbar' g jV) (j' : U ⟶ P') [IsOpenImmersion j']
    (K : DerivedCategory.Plus (Sheaves U n)) :
    Nonempty ((nativeDerivedShriekPlus jV n).obj ((RfShriekΛ n j' fbar').obj K) ≅
      (RfShriekΛ n (j' ≫ jP) g).obj K) := by sorry
