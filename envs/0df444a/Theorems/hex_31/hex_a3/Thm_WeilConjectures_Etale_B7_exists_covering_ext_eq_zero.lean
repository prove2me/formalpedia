-- Prove2me | Theorems.hex_31.hex_a3.Thm_WeilConjectures_Etale_B7_exists_covering_ext_eq_zero
-- name    : WeilConjectures.Etale.B7.exists_covering_ext_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:06:42.668663+00:00
-- url     : https://prove2.me/theorems/31a3e8fe-8756-5064-9443-bb7c0bb1654f
-- title:
--   Cohomology classes of positive degree vanish locally
-- statement:
--   Let $(\mathcal C,J)$ be a site (objects in universe $u+1$, morphisms in $u$) whose category of abelian sheaves has enough injectives. For every abelian sheaf $M$, object $T$ and $\xi\in\operatorname{Ext}^{q+1}(\mathbb Z[T],M)$, there is a covering sieve $R$ of $T$ such that the restriction of $\xi$ along every arrow of $R$ is zero.
-- source:
--   Standard fact (higher cohomology classes are locally zero); auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  [EnoughInjectives (Sheaf J Ab.{u + 1})]

theorem WeilConjectures.Etale.B7.exists_covering_ext_eq_zero (q : ℕ) :
    ∀ (M : Sheaf J Ab.{u + 1}) {T : C} (ξ : Ext (freeSheaf J T) M (q + 1)),
      ∃ R ∈ J T, ∀ {U : C} (a : U ⟶ T), R a →
        (Ext.mk₀ ((freeSheafFunctor J).map a)).comp ξ (zero_add _) = 0 := by sorry
