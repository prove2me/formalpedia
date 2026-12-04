-- Prove2me | Theorems.hex_36.hex_cc.Thm_GlobalTheory_Fc_LgModel_not_largeBaseProperty_of_disjoint
-- name    : GlobalTheory.Fc.LgModel.not_largeBaseProperty_of_disjoint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:17:09.632414+00:00
-- url     : https://prove2.me/theorems/36ccc7a7-4654-5ee4-9f16-8cd21afb1419
-- title:
--   Lg Model: not large Base Property of disjoint
-- statement:
--   The Lg Model construction uses the not large Base Property of disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NotLargeBaseConditionDisjoint.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NotLargeBaseConditionDisjoint.lean#L40-L47

import Mathlib
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_7a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotLargeBaseConditionDisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.LgModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
variable {KP : ∀ B : Base, Fr B.toPre → Prop} {Q Q' R : V4.Slot} {Bd : BdT} {Lk : LkT Bd}

theorem GlobalTheory.Fc.LgModel.not_largeBaseProperty_of_disjoint (hH : DC.HostExQ) (hLP : LevelPrime) (h2b : StandardLattice.SiegelMassRatioCM)
    (hK : GroupRetwisting.BaseCond KP) (hE : V4.ExTrue KP Q) (hd : ∀ K X f T c, Q K X f T c → ¬ R K X f T c) : ¬ LargeBaseCondition KP Q R := by sorry
