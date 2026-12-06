-- Prove2me | Theorems.hex_07.hex_70.Thm_WeilConjectures_CurveTrace_extResolutionCocycle_postcomp
-- name    : WeilConjectures.CurveTrace.extResolutionCocycle_postcomp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:32:51.34518+00:00
-- url     : https://prove2.me/theorems/07708aef-25c1-4d9d-a46d-5177c3b4bf3e
-- title:
--   Composition of Ext classes computed by injective resolutions and a map of resolutions
-- statement:
--   Let $\mathcal C$ be an abelian category with Ext groups and a derived category, $R$, $S$ injective resolutions of $A$, $B$ and $\varphi:R\to S$ a map of resolutions over $a:A\to B$. For a cocycle $x$ of degree $n$ from $X[0]$ to $R$, the Ext class of $x$ composed with the degree-0 class of $a$ is the Ext class of the cocycle $x$ followed by $\varphi$.
-- source:
--   Auxiliary lemma of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits Abelian CochainComplex HomComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe w
variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory C]
  {X A B : C} (R : InjectiveResolution A) (S : InjectiveResolution B)
  {a : A ⟶ B} (φ : InjectiveResolution.Hom R S a) {n : ℕ}
  (x : Cocycle ((singleFunctor C 0).obj X) R.cochainComplex n)

theorem WeilConjectures.CurveTrace.extResolutionCocycle_postcomp :
    (R.extEquivCohomologyClass.symm (.mk x)).comp (Ext.mk₀ a) (add_zero n) =
      S.extEquivCohomologyClass.symm (.mk (x.postcomp φ.hom')) := by sorry
