-- Prove2me | Theorems.hex_05.hex_b6.Thm_GlobalTheory_SchwClm_finset_sup_le_norm_toWeighted
-- name    : GlobalTheory.SchwClm.finset_sup_le_norm_toWeighted
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:04:59.896326+00:00
-- url     : https://prove2.me/theorems/05b67c94-c72f-4d30-868a-af8d059a0df8
-- title:
--   Schw Clm: finset sup le norm to Weighted
-- statement:
--   The Schw Clm construction uses the finset sup le norm to Weighted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralEqOfDerivs.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralEqOfDerivs.lean#L62-L67

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_ad.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwClm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.SchwClm.finset_sup_le_norm_toWeighted (s : Finset (ℕ × ℕ)) (f : SchwartzMap V ℂ) :
    s.sup (schwartzSeminormFamily ℂ V ℂ) f ≤ ‖toWeighted s f‖ := by sorry
