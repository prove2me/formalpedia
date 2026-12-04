-- Prove2me | Theorems.hex_12.hex_d6.Thm_GlobalTheory_LowIrr_rowOp_zyW_natAdd
-- name    : GlobalTheory.LowIrr.rowOp_zyW_natAdd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:47:25.800484+00:00
-- url     : https://prove2.me/theorems/12d61213-2181-5750-b9dd-72aee75acd38
-- title:
--   Low Irr: row Op zy W nat Add
-- statement:
--   The Low Irr construction uses the row Op zy W nat Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L24-L27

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

theorem GlobalTheory.LowIrr.rowOp_zyW_natAdd (P Q R S : ℕ) (c d : Fin S) :
    GlobalTheory.Capelli.rowOp ℂ (zyW P Q R S) (Fin.natAdd R c) (Fin.natAdd R d) =
      GlobalTheory.Capelli.rowOp ℂ (yS P Q R S) c d := by sorry
