-- Prove2me | Theorems.hex_2a.hex_37.Thm_WeilConjectures_Etale_TraceFlat_shriekCompFiniteMap_stalkGenerator
-- name    : WeilConjectures.Etale.TraceFlat.shriekCompFiniteMap_stalkGenerator
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:41.97489+00:00
-- url     : https://prove2.me/theorems/2a3783f3-214f-582b-b902-e6e88f6db3a4
-- title:
--   The comparison $(f\circ a)_!\to f_*a_!$ on stalk generators
-- statement:
--   Let $a:V\to C$ be étale, $f:C\to X$ finite with $f\circ a$ étale, and $u$ a geometric point of $V$ with separably closed field (universe $0$). On the stalk generator at $u$, the comparison $(f\circ a)_!G\to f_*a_!G$, read through the stalk isomorphism of $(f\circ a)^{*}$, is the stalk at $u$ of the unit $G\to(f\circ a)^{*}f_*a_!G$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_c5.hex_71.Def_WeilConjectures_Etale_TraceFlatShriekFiniteMapHeavy
import Mathlib
import Definitions.hex_28.hex_8a.Def_WeilConjectures_Etale_TraceFlatShriekStalkGenerator

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsSepClosed K] (u : Spec (.of K) ⟶ V)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.shriekCompFiniteMap_stalkGenerator (G : SmallEtaleAbelianSheaf V) :
    shriekStalkGenerator (a ≫ f) (u ≫ (a ≫ f)) ⟨u, rfl⟩ G ≫
      (Scheme.pointSmallEtale (u ≫ (a ≫ f))).sheafFiber.map ((shriekCompFiniteMap a f).app G) ≫
      (sheafFiberPullbackIso (a ≫ f) u).hom.app ((shriek a ⋙ smallEtalePushforward f).obj G) =
    (Scheme.pointSmallEtale u).sheafFiber.map ((shriekCompFiniteUnit a f).app G) := by sorry
