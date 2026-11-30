-- Prove2me | Theorems.hex_38.hex_e9.Thm_GlobalTheory_Chamber_NonProp_pr_mem
-- name    : GlobalTheory.Chamber.NonProp.pr_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:57:04.152143+00:00
-- url     : https://prove2.me/theorems/38e9f1a9-d6f2-462e-be19-a1302dd32fec
-- title:
--   Non Prop: pr mem
-- statement:
--   The Non Prop construction uses the pr mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RootsWeightsPairwiseIndependent.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RootsWeightsPairwiseIndependent.lean#L17-L17

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_0e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootsWeightsPairwiseIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.NonProp
variable {k : ℕ}

theorem GlobalTheory.Chamber.NonProp.pr_mem (T : Finset (SV k)) (x : A0 k) : pr T x ∈ aP T := by sorry
