-- Prove2me | Theorems.hex_26.hex_19.Thm_P2M_GlobalTheory_JSW_norm_one_apply_le__2e9ff43e53ac
-- name    : P2M_GlobalTheory_JSW_norm_one_apply_le__2e9ff43e53ac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:55.35705+00:00
-- url     : https://prove2.me/theorems/26192f36-6e47-5dd8-910b-47a1113da134
-- title:
--   P2 M Global Theory JSW norm one apply le  2e9ff43e53ac: P2 M Global Theory JSW norm one apply le  2e9ff43e53ac
-- statement:
--   The P2 M Global Theory JSW norm one apply le  2e9ff43e53ac construction uses the P2 M Global Theory JSW norm one apply le  2e9ff43e53ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKerOpRowFreqColGL.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKerOpRowFreqColGL.lean#L20-L21

import Mathlib
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_63.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroup
import Definitions.hex_54.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKerOpRowFreqColGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.JSW
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW

theorem P2M_GlobalTheory_JSW_norm_one_apply_le__2e9ff43e53ac {a : ℕ} (i j : Fin a) : ‖(1 : Matrix (Fin a) (Fin a) ℂ) i j‖ ≤ 1 := by sorry

alias «GlobalTheory».«JSW».«norm_one_apply_le'» := P2M_GlobalTheory_JSW_norm_one_apply_le__2e9ff43e53ac
