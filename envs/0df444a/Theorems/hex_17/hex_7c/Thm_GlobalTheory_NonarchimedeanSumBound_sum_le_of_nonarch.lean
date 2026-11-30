-- Prove2me | Theorems.hex_17.hex_7c.Thm_GlobalTheory_NonarchimedeanSumBound_sum_le_of_nonarch
-- name    : GlobalTheory.NonarchimedeanSumBound.sum_le_of_nonarch
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:48:48.7168+00:00
-- url     : https://prove2.me/theorems/177c59fb-d086-52df-9949-a02a27e96eb5
-- title:
--   Nonarchimedean Sum Bound: sum le of nonarch
-- statement:
--   The Nonarchimedean Sum Bound construction uses the sum le of nonarch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLeOfNonarch.lean#L5-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLeOfNonarch.lean#L5-L15

import Mathlib
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLeOfNonarch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NonarchimedeanSumBound

theorem GlobalTheory.NonarchimedeanSumBound.sum_le_of_nonarch {K : Type} [Field K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean (⇑w : K → ℝ)) {ι : Type} (s : Finset ι) (f : ι → K) {c : ℝ}
    (hc : (0 : ℝ) ≤ c) (h : ∀ i ∈ s, (w : K → ℝ) (f i) ≤ c) :
    (w : K → ℝ) (∑ i ∈ s, f i) ≤ c := by sorry
