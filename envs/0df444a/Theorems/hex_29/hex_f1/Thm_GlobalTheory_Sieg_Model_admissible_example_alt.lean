-- Prove2me | Theorems.hex_29.hex_f1.Thm_GlobalTheory_Sieg_Model_admissible_example_alt
-- name    : GlobalTheory.Sieg.Model.admissible_example_alt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:13:51.535+00:00
-- url     : https://prove2.me/theorems/29f1fab3-8519-4909-be36-64ca65e17209
-- title:
--   Model: admissible example alt
-- statement:
--   The Model construction uses the admissible example alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MultipliableAndSgNeZero.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MultipliableAndSgNeZero.lean#L10-L17

import Mathlib
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Model

theorem GlobalTheory.Sieg.Model.admissible_example_alt : admitted 5 ![1 / 3, 0] := by sorry
