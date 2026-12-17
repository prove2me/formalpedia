-- Prove2me | Theorems.hex_0b.hex_1d.Thm_GlobalTheory_FrameDegSize_gamma_add_log_two_pi_le
-- name    : GlobalTheory.FrameDegSize.gamma_add_log_two_pi_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:50:54.178936+00:00
-- url     : https://prove2.me/theorems/0b1d032f-0c9a-5479-9858-434c9e788b9e
-- title:
--   Frame Deg Size: gamma add log two pi le
-- statement:
--   The Frame Deg Size construction uses the gamma add log two pi le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfSubMulLogOmLe.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfSubMulLogOmLe.lean#L41-L48

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfSubMulLogOmLe
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.FrameDegSize

theorem GlobalTheory.FrameDegSize.gamma_add_log_two_pi_le : Real.eulerMascheroniConstant + Real.log (2 * Real.pi) ≤ 4 := by sorry
