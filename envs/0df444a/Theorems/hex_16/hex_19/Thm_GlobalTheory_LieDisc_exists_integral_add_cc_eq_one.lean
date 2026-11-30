-- Prove2me | Theorems.hex_16.hex_19.Thm_GlobalTheory_LieDisc_exists_integral_add_cc_eq_one
-- name    : GlobalTheory.LieDisc.exists_integral_add_cc_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:49:46.286901+00:00
-- url     : https://prove2.me/theorems/16198cad-f73c-4d08-8fa4-a481be3fe070
-- title:
--   Lie Disc: exists integral add cc eq one
-- statement:
--   The Lie Disc construction uses the exists integral add cc eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralTraceOneUnramified.lean#L10-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralTraceOneUnramified.lean#L10-L73

import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
import Definitions.hex_94.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralTraceOneUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
noncomputable section
open GlobalTheory GlobalTheory.LieDisc

theorem GlobalTheory.LieDisc.exists_integral_add_cc_eq_one : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
    Unr E → ∃ t : E, IsIntegral ℤ t ∧ t + cc t = 1 := by sorry
