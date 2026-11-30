-- Prove2me | Theorems.hex_26.hex_1f.Thm_GlobalTheory_EndLoc_IsRAct_comp_comm
-- name    : GlobalTheory.EndLoc.IsRAct.comp_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:54:57.075592+00:00
-- url     : https://prove2.me/theorems/261f2b9b-ba37-5ca7-9119-ca4c6478bc96
-- title:
--   Is RAct: comp comm
-- statement:
--   The Is RAct construction uses the comp comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToRingActOpOfRingAct.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToRingActOpOfRingAct.lean#L71-L73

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

theorem GlobalTheory.EndLoc.IsRAct.comp_comm {O : Type} [CommRing O] {A : Over S} [GrpObj A] {act : O → (A ⟶ A)}
    (h : IsRAct A act) (a b : O) : act a ≫ act b = act b ≫ act a := by sorry
