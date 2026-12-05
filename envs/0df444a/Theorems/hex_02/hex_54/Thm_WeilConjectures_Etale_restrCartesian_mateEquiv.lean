-- Prove2me | Theorems.hex_02.hex_54.Thm_WeilConjectures_Etale_restrCartesian_mateEquiv
-- name    : WeilConjectures.Etale.restrCartesian_mateEquiv
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:38:46.315993+00:00
-- url     : https://prove2.me/theorems/025437fa-4300-5902-bf26-a94aa3e78ff3
-- title:
--   The open restriction isomorphism is the mate of the exchange of pushforwards
-- statement:
--   For a cartesian square $(j_P,r,g,j_V)$ of open immersions $j_P$, $j_V$, the mate of the exchange of pushforwards $g_*j_{P*}\cong j_{V*}r_*$ for the adjunctions $j_P^*\dashv j_{P*}$, $j_V^*\dashv j_{V*}$ is the isomorphism $j_V^*g_*\cong r_*j_P^*$ (`restrCartesianPushforwardIso`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (restrCartesianPushforwardIso)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
  (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)

theorem WeilConjectures.Etale.restrCartesian_mateEquiv :
    (mateEquiv (restrAdj jP) (restrAdj jV)).symm (smallEtalePushforwardExchange H.w).hom =
      (restrCartesianPushforwardIso jV g r jP H.flip).hom := by sorry
