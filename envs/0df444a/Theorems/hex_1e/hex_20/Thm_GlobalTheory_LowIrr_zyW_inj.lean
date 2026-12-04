-- Prove2me | Theorems.hex_1e.hex_20.Thm_GlobalTheory_LowIrr_zyW_inj
-- name    : GlobalTheory.LowIrr.zyW_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:47:58.211902+00:00
-- url     : https://prove2.me/theorems/1e20d3f3-f3c9-5411-9694-b336e704859b
-- title:
--   Low Irr: zy W inj
-- statement:
--   The Low Irr construction uses the zy W inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L14-L17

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

theorem GlobalTheory.LowIrr.zyW_inj (P Q R S : ℕ) : Function.Injective (zyW P Q R S) := by sorry
