-- Prove2me | Theorems.hex_14.hex_5e.Thm_WeilConjectures_Etale_L2ru1_restrCompPlusIso_eq_pullPlusRestrComp
-- name    : WeilConjectures.Etale.L2ru1.restrCompPlusIso_eq_pullPlusRestrComp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:11.377989+00:00
-- url     : https://prove2.me/theorems/145e4936-07cd-515e-adbc-a6c3b0068500
-- title:
--   Two constructions of the composition isomorphism of derived restrictions agree
-- statement:
--   For open immersions $v:X\to T$ and $t:T\to P$, the isomorphism $(tv)^*\cong v^*t^*$ on $D^+$ obtained as the conjugate of the derived composition isomorphism of pushforwards (`restrCompPlusIso v t`) equals the inverse of the lift of the sheaf-level restriction composition isomorphism (`pullPlusRestrComp v t`).
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.10), p. 115, and (3.6.4)$_*$, p. 110. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_4d.Def_WeilConjectures_Etale_PullPlusRestrComp
import Definitions.hex_d1.hex_56.Def_WeilConjectures_Etale_RestrCompPlusIso

open WeilConjectures WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.L2ru1.restrCompPlusIso_eq_pullPlusRestrComp {X T P : Scheme.{0}} (v : X ⟶ T) [IsOpenImmersion v]
    (t : T ⟶ P) [IsOpenImmersion t] :
    restrCompPlusIso v t = (pullPlusRestrComp v t).symm := by sorry
