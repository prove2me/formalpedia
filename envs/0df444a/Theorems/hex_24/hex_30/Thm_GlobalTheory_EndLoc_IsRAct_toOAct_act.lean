-- Prove2me | Theorems.hex_24.hex_30.Thm_GlobalTheory_EndLoc_IsRAct_toOAct_act
-- name    : GlobalTheory.EndLoc.IsRAct.toOAct_act
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:07:31.170637+00:00
-- url     : https://prove2.me/theorems/24307cb4-bad2-432c-841c-f50203a437b1
-- title:
--   Is RAct: to OAct act
-- statement:
--   The Is RAct construction uses the to OAct act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToRingActOpOfRingAct.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToRingActOpOfRingAct.lean#L64-L65

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndLoc
variable {S : Scheme.{0}} {O : Type} [Ring O]
attribute [instance] ActRep.grp

theorem GlobalTheory.EndLoc.IsRAct.toOAct_act {O : Type} [CommRing O] {A : Over S} [GrpObj A] {act : O → (A ⟶ A)}
    (h : IsRAct A act) : h.toOAct.act = act := by sorry

attribute [defeq] GlobalTheory.EndLoc.IsRAct.toOAct_act
