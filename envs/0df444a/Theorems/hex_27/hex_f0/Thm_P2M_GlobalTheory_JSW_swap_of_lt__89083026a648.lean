-- Prove2me | Theorems.hex_27.hex_f0.Thm_P2M_GlobalTheory_JSW_swap_of_lt__89083026a648
-- name    : P2M_GlobalTheory_JSW_swap_of_lt__89083026a648
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:04:55.465051+00:00
-- url     : https://prove2.me/theorems/27f0e33d-bb17-59d5-a84b-4eee29aa981f
-- title:
--   P2 M Global Theory JSW swap of lt  89083026a648: P2 M Global Theory JSW swap of lt  89083026a648
-- statement:
--   The P2 M Global Theory JSW swap of lt  89083026a648 construction uses the P2 M Global Theory JSW swap of lt  89083026a648 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecMatEqAdd.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecMatEqAdd.lean#L22-L23

import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
import Definitions.hex_62.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroupStatement
import Definitions.hex_05.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecMatEqAdd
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
variable {n : ℕ}
open scoped Matrix

theorem P2M_GlobalTheory_JSW_swap_of_lt__89083026a648 {ρ j i : Fin n} (hj : j ≤ ρ) (hi : ρ < i) : Equiv.swap j ρ i = i := by sorry

alias «GlobalTheory».«JSW».«swap_of_lt'» := P2M_GlobalTheory_JSW_swap_of_lt__89083026a648
