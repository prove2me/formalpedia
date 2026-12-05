-- Prove2me | Theorems.hex_35.hex_42.Thm_WeilConjectures_PoincareDuality_TraceFK_betaConst_unit_tZ
-- name    : WeilConjectures.PoincareDuality.TraceFK.betaConst_unit_tZ
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:42.126479+00:00
-- url     : https://prove2.me/theorems/3542c5dd-6dda-5f3b-9008-57058c5655c1
-- title:
--   The unit of constant sheaves under pullback
-- statement:
--   The pullback of the global section $1$ of the constant sheaf $\mathbb Z$ is the global section $1$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction

open WeilConjectures WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.Etale.GabberAffine

theorem WeilConjectures.PoincareDuality.TraceFK.betaConst_unit_tZ {X Y : Scheme.{0}} (f : Y ⟶ X) :
    (const Y (AddCommGrpCat.of (ULift.{1} ℤ))).obj.map (tZ f).op
      ((betaConst f (AddCommGrpCat.of (ULift.{1} ℤ))).hom.app (op (termObj X))
        ((constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} (termIsTerminal X)).unit.app
          (AddCommGrpCat.of (ULift.{1} ℤ)) (ULift.up 1))) =
    (constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} (termIsTerminal Y)).unit.app
      (AddCommGrpCat.of (ULift.{1} ℤ)) (ULift.up 1) := by sorry
