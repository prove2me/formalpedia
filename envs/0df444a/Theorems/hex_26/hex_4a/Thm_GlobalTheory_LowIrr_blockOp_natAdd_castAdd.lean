-- Prove2me | Theorems.hex_26.hex_4a.Thm_GlobalTheory_LowIrr_blockOp_natAdd_castAdd
-- name    : GlobalTheory.LowIrr.blockOp_natAdd_castAdd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:44:39.026937+00:00
-- url     : https://prove2.me/theorems/264af7cf-c774-5fe6-b2fb-bf52727a2d8f
-- title:
--   Low Irr: block Op nat Add cast Add
-- statement:
--   The Low Irr construction uses the block Op nat Add cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L55-L57

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_84.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.LowIrr

theorem GlobalTheory.LowIrr.blockOp_natAdd_castAdd (P Q R S : ℕ) (c : Fin S) (d : Fin R) :
    blockOp P Q R S (Fin.natAdd R c) (Fin.castAdd S d) = 0 := by sorry
