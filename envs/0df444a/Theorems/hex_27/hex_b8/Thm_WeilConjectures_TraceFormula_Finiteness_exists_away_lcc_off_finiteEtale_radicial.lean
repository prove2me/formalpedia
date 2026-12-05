-- Prove2me | Theorems.hex_27.hex_b8.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_lcc_off_finiteEtale_radicial
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_away_lcc_off_finiteEtale_radicial
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:23.167784+00:00
-- url     : https://prove2.me/theorems/27b8f893-4ad9-5266-bec0-c3bd34bf9155
-- title:
--   Generic structure of a constructible sheaf on the projective line
-- statement:
--   Let $A$ be a noetherian domain and $F$ constructible torsion on $\mathbb P^1_A$. There are $a\ne0$, a finite radicial extension $B$ of $A_a$ (noetherian domain), and a closed $Z\subset\mathbb P^1_B$ finite étale over $B$ such that the pullback of $F$ to $\mathbb P^1_B\setminus Z$ is finite locally constant.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fa.hex_67.Def_WeilConjectures_TraceFormula_FinitenessStratMain

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial
open WeilConjectures.ProjLine WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] ULift.algebra'

theorem WeilConjectures.TraceFormula.Finiteness.exists_away_lcc_off_finiteEtale_radicial {A : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] {F : SmallEtaleAbelianSheaf (P1 A)} (hF : IsConstructibleTorsion F) :
    ∃ (a : A) (_ : a ≠ 0) (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsNoetherianRing B)
      (_ : Algebra (Localization.Away a) B),
      IsFiniteRadicialExt (Localization.Away a) B (ringExpChar A) ∧
      ∃ (Z : Scheme.{0}) (i : Z ⟶ P1 B) (_ : IsClosedImmersion i),
        IsFinite (i ≫ P1.π B) ∧ Etale (i ≫ P1.π B) ∧
        IsFiniteLocallyConstant ((smallEtalePullback (jCompl i)).obj
          ((smallEtalePullback (P1.bcMap (Localization.Away a) B ≫
            P1.bcMap A (Localization.Away a))).obj F)) := by sorry
