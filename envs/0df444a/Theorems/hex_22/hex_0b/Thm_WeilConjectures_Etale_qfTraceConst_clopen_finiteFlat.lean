-- Prove2me | Theorems.hex_22.hex_0b.Thm_WeilConjectures_Etale_qfTraceConst_clopen_finiteFlat
-- name    : WeilConjectures.Etale.qfTraceConst_clopen_finiteFlat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:14:25.665738+00:00
-- url     : https://prove2.me/theorems/220bce32-a223-5fa1-b369-0d3fb8700aee
-- title:
--   (Var 4) for a finite model with open and closed section: the degree-zero trace is the finite flat trace
-- statement:
--   Let $j:U\to P$ be an open and closed immersion and $p:P\to Y$ finite with $u=pj$ flat of finite presentation, and $M$ an abelian group. The degree-zero trace $\sigma:R^0(j,p)_!M_U\to M_Y$ of the finite model $(j,p)$ (`qfTraceConst (openFiniteModel j p)`) equals $\theta:R^0(j,p)_!M_U\cong u_*M_U$ (`openFiniteModelHigherZeroIso`), followed by $u_*$ of $M_U\cong u^*M_Y$ (`constIso`) and the finite flat trace $u_*u^*M_Y\to M_Y$ (`finiteFlatTrace u`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3 (Var 4), p. 264, and 6.2.3.1, p. 264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_e4.hex_d4.Def_WeilConjectures_Etale_TraceFlatClopenRankHeavy
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_48.hex_e8.Def_WeilConjectures_Etale_TraceFlatSiteRankHeavy
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Definitions.hex_d9.hex_c1.Def_WeilConjectures_PoincareDuality_TraceFKQfTracePointModelHeavy
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality.TraceFK
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.qfTraceConst_clopen_finiteFlat {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j]
    (p : P ⟶ Y) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (M : Ab.{1}) :
    (qfTraceConst (openFiniteModel j p)).app M =
      (openFiniteModelHigherZeroIso j p).hom.app (const U M) ≫
        (smallEtalePushforward (j ≫ p)).map (constIso (j ≫ p) M).inv ≫
        (finiteFlatTrace (j ≫ p)).hom.app (const Y M) := by sorry
