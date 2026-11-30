-- Prove2me | Theorems.hex_25.hex_4e.Thm_GlobalTheory_EtC_Tr_isEmpty_of_fibrePointsLE_zero
-- name    : GlobalTheory.EtC.Tr.isEmpty_of_fibrePointsLE_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:26.812434+00:00
-- url     : https://prove2.me/theorems/254ea4a3-1fbf-48d3-aedc-89c5256f6667
-- title:
--   Tr: is Empty of fibre Points LE zero
-- statement:
--   The Tr construction uses the is Empty of fibre Points LE zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsEmptyOfFibreFieldPointsCardLEZero.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsEmptyOfFibreFieldPointsCardLEZero.lean#L7-L11

import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_85.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsEmptyOfFibreFieldPointsCardLEZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr

theorem GlobalTheory.EtC.Tr.isEmpty_of_fibrePointsLE_zero {Z X : Scheme.{0}} (f : Z ⟶ X) (h : FibrePointsLE f 0) :
    IsEmpty Z := by sorry
