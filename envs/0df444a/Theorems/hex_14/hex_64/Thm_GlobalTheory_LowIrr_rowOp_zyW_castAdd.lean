-- Prove2me | Theorems.hex_14.hex_64.Thm_GlobalTheory_LowIrr_rowOp_zyW_castAdd
-- name    : GlobalTheory.LowIrr.rowOp_zyW_castAdd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:47:31.765909+00:00
-- url     : https://prove2.me/theorems/1464658b-4218-55ee-9930-ff6ebbacd774
-- title:
--   Low Irr: row Op zy W cast Add
-- statement:
--   The Low Irr construction uses the row Op zy W cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L19-L22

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

theorem GlobalTheory.LowIrr.rowOp_zyW_castAdd (P Q R S : ℕ) (c d : Fin R) :
    GlobalTheory.Capelli.rowOp ℂ (zyW P Q R S) (Fin.castAdd S c) (Fin.castAdd S d) =
      GlobalTheory.Capelli.rowOp ℂ (zR P Q R S) c d := by sorry
