-- Prove2me | Theorems.hex_0d.hex_b1.Thm_GlobalTheory_SgInf_RegLimit_sq_le_four
-- name    : GlobalTheory.SgInf.RegLimit.sq_le_four
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:00:52.35291+00:00
-- url     : https://prove2.me/theorems/0db10ca4-f0a5-58de-a702-fc67ad803ad9
-- title:
--   Reg Limit: sq le four
-- statement:
--   The Reg Limit construction uses the sq le four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousLimitUniformCauchy.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousLimitUniformCauchy.lean#L9-L18

import Definitions.hex_22.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarCompactLtTop
import Definitions.hex_66.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousLimitUniformCauchy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.RegLimit

theorem GlobalTheory.SgInf.RegLimit.sq_le_four (a e b : ENNReal) (h : a ≤ e + b) : a ^ 2 ≤ 4 * (e ^ 2 + b ^ 2) := by sorry
