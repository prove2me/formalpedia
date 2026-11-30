-- Prove2me | Theorems.hex_09.hex_6e.Thm_GlobalTheory_LKMid_Example_exists_cls_mark
-- name    : GlobalTheory.LKMid.Example.exists_cls_mark
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:45:22.599635+00:00
-- url     : https://prove2.me/theorems/096ee22d-5dc8-5555-819e-a507250a3881
-- title:
--   Example: exists cls mark
-- statement:
--   The Example construction uses the exists cls mark property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRootSelectionUnitaryRankOne.lean#L365-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRootSelectionUnitaryRankOne.lean#L365-L366

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid
open GlobalTheory.LKMid.Example
open GlobalTheory.LKTrip.Example

theorem GlobalTheory.LKMid.Example.exists_cls_mark : ∃ q : Cls (ex 1 one_ne_zero), ∃ P : Pair (ex 1 one_ne_zero), Quot.mk _ P = q ∧ ∃ μ, P.Mark μ := by sorry
