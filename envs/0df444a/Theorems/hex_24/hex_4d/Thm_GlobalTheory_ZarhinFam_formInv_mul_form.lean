-- Prove2me | Theorems.hex_24.hex_4d.Thm_GlobalTheory_ZarhinFam_formInv_mul_form
-- name    : GlobalTheory.ZarhinFam.formInv_mul_form
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:43:25.32874+00:00
-- url     : https://prove2.me/theorems/244d6c51-3b24-5fa5-b575-5afa7bb9851c
-- title:
--   Zarhin Fam: form Inv mul form
-- statement:
--   The Zarhin Fam construction uses the form Inv mul form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormMulTransposeMulFormInvMem.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormMulTransposeMulFormInvMem.lean#L39-L40

import Mathlib
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntMatrixTransposeMulEqSmulOne
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam

theorem GlobalTheory.ZarhinFam.formInv_mul_form {d : ℕ} (hd : 0 < d) : formInv d * form d = 1 := by sorry
