-- Prove2me | Theorems.hex_43.hex_08.Thm_GlobalTheory_T_isEmpty_of_fibreFieldPointsCardLE_zero
-- name    : GlobalTheory.T.isEmpty_of_fibreFieldPointsCardLE_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:29:06.815447+00:00
-- url     : https://prove2.me/theorems/43083727-f728-5236-a672-356b32948156
-- title:
--   T: is Empty of fibre Field Points Card LE zero
-- statement:
--   The T construction uses the is Empty of fibre Field Points Card LE zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsEmptyOfFibreFieldPointsCardLEZeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsEmptyOfFibreFieldPointsCardLEZeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_85.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsEmptyOfFibreFieldPointsCardLEZero
import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_2a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsEmptyOfFibreFieldPointsCardLEZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isEmpty_of_fibreFieldPointsCardLE_zero : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X), GlobalTheory.EtC.Tr.FibrePointsLE f 0 → IsEmpty Z := by sorry
