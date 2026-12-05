-- Prove2me | Theorems.hex_39.hex_34.Thm_WeilConjectures_Etale_ShStalk_stalk_baseChange
-- name    : WeilConjectures.Etale.ShStalk.stalk_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:53.184153+00:00
-- url     : https://prove2.me/theorems/39343b94-0117-575d-8358-166b173e9af3
-- title:
--   The stalk of the base change morphism is the restriction to strict henselization fibres
-- statement:
--   Let $Y'=Y\times_XX'$ be a cartesian square with $f:Y\to X$, $g:X'\to X$, $f':Y'\to X'$, $g':Y'\to Y$, $f$ and $f'$ quasi-compact and quasi-separated, and $s'$ a geometric point of $X'$ with separably closed field (universe $u$). Under the identifications of $(R^qf_*G)_{gs'}$ with $H^q(Y\times_X\operatorname{Spec}\mathcal O^{sh}_{gs'},G|)$ and of $(R^qf'_*g'^{*}G)_{s'}$ with $H^q(Y'\times_{X'}\operatorname{Spec}\mathcal O^{sh}_{s'},(g'^{*}G)|)$, the stalk at $s'$ of the base change morphism $g^{*}R^qf_*G\to R^qf'_*g'^{*}G$ is the map `PhiBC` induced by restriction.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_a2.hex_3b.Def_WeilConjectures_Etale_ProLimitCartanHeavy2
import Definitions.hex_c4.hex_a1.Def_WeilConjectures_Etale_ProLimitCompareHeavy1
import Definitions.hex_f2.hex_84.Def_WeilConjectures_Etale_ProLimitCompareHeavy2
import Definitions.hex_5f.hex_ca.Def_WeilConjectures_Etale_ProLimitCoverHeavy
import Definitions.hex_91.hex_fe.Def_WeilConjectures_Etale_ProLimitDescendedRefinementHeavy
import Definitions.hex_79.hex_05.Def_WeilConjectures_Etale_ProLimitStalkHeavy
import Mathlib
import Definitions.hex_3d.hex_45.Def_WeilConjectures_Etale_StalkBaseChange

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ShStalk
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
open ProLim CohPb
variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

theorem WeilConjectures.Etale.ShStalk.stalk_baseChange (q : ℕ) (G : SmallEtaleAbelianSheaf Y)
    (z : ToType ((Scheme.pointSmallEtale (s' ≫ g)).sheafFiber.obj
      ((higherDirectImage f q).obj G))) :
    WeilConjectures.Etale.ShStalk.stalkEquiv s' f' q ((smallEtalePullback g').obj G)
        ((Scheme.pointSmallEtale s').sheafFiber.map (higherDirectImageBaseChange h q G)
          ((sheafFiberPullbackIso g s').hom.app ((higherDirectImage f q).obj G) z)) =
      PhiBC h s' q G (WeilConjectures.Etale.ShStalk.stalkEquiv (s' ≫ g) f q G z) := by sorry
