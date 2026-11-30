-- Prove2me | Theorems.hex_16.hex_df.Thm_GlobalTheory_IntegralAlgebraMapNormBound_norm_algebraMap_le_one
-- name    : GlobalTheory.IntegralAlgebraMapNormBound.norm_algebraMap_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:24:50.697063+00:00
-- url     : https://prove2.me/theorems/16df7cc4-9a52-41e7-aacb-33521be70b0f
-- title:
--   Integral Algebra Map Norm Bound: norm algebra Map le one
-- statement:
--   The Integral Algebra Map Norm Bound construction uses the norm algebra Map le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAlgebraMapLeOne.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAlgebraMapLeOne.lean#L7-L13

import Mathlib
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAlgebraMapLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralAlgebraMapNormBound
open Polynomial

theorem GlobalTheory.IntegralAlgebraMapNormBound.norm_algebraMap_le_one {l : ℕ} [Fact (Nat.Prime l)] (c : ℤ_[l]) :
    ‖algebraMap ℤ_[l] (PadicAlgCl l) c‖ ≤ 1 := by sorry
