-- Prove2me | Theorems.hex_2c.hex_81.Thm_GlobalTheory_AlmostEt_valuation_nnreal_natCast_le_one
-- name    : GlobalTheory.AlmostEt.valuation_nnreal_natCast_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:11:01.744163+00:00
-- url     : https://prove2.me/theorems/2c81fe31-7bb9-512a-b429-1d477ef978ab
-- title:
--   Almost Et: valuation nnreal nat Cast le one
-- statement:
--   The Almost Et construction uses the valuation nnreal nat Cast le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatCastEqOneOfCoprime.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatCastEqOneOfCoprime.lean#L7-L12

import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastEqOneOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.valuation_nnreal_natCast_le_one {L : Type} [Field L] (v : Valuation L ℝ≥0) (n : ℕ) : v (n : L) ≤ 1 := by sorry
