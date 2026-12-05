-- Prove2me | Theorems.hex_08.hex_e5.Thm_WeilConjectures_TraceFormula_Proj_Good_P1W
-- name    : WeilConjectures.TraceFormula.Proj.Good.P1W
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:54.075437+00:00
-- url     : https://prove2.me/theorems/08e5a567-9f57-5135-b847-1807414a75a5
-- title:
--   Good restriction maps pass to the projective line
-- statement:
--   Let $W$ be locally noetherian, quasi-compact and quasi-separated, with `HasESurj W`, and $g:W_0\to W$ a closed immersion with `Good g`. Then `Good (P1W.map g)`. Here `Good g` means that the restriction map $H^q(Y,F)\to H^q(Y_0,g^*F)$ is bijective for every torsion sheaf $F$ and every $q$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_23.Def_WeilConjectures_TraceFormula_ProjGoodFinite
import Definitions.hex_d7.hex_40.Def_WeilConjectures_TraceFormula_ProjP1N

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale WeilConjectures.Etale.LambdaInj
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.TraceFormula.Proj.Good.P1W {W W₀ : Scheme.{0}} (g : W₀ ⟶ W) [IsClosedImmersion g] [IsLocallyNoetherian W]
    [CompactSpace W] [QuasiSeparatedSpace W] (hW : HasESurj W) (hg : Good g) :
    Good (WeilConjectures.TraceFormula.Proj.P1W.map g) := by sorry
