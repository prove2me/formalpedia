-- Prove2me | Theorems.hex_27.hex_c3.Thm_GlobalTheory_Sieg_Model_hasProd_pow
-- name    : GlobalTheory.Sieg.Model.hasProd_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:24:14.645741+00:00
-- url     : https://prove2.me/theorems/27c37dce-499f-47cd-aa43-7122b801fb0f
-- title:
--   Model: has Prod pow
-- statement:
--   The Model construction uses the has Prod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MultipliableAndSgNeZero.lean#L104-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MultipliableAndSgNeZero.lean#L104-L106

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

theorem GlobalTheory.Sieg.Model.hasProd_pow {f : ℕ → ℂ} {P : ℂ} (h : HasProd f P) (k : ℕ) : HasProd (fun m => (f m) ^ k) (P ^ k) := by sorry
