-- Prove2me | solution 1 for GlobalTheory.NonarchimedeanSumBound.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:19:01.38026+00:00
-- url     : https://prove2.me/submissions/f38e2e7a-0dac-42de-8540-f2080defc44d

import Mathlib
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLeOfNonarch
import Theorems.hex_17.hex_7c.Thm_GlobalTheory_NonarchimedeanSumBound_sum_le_of_nonarch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NonarchimedeanSumBound
namespace GlobalTheory.NonarchimedeanSumBound
theorem _root_.solution : ∀ {K : Type} [inst : Field K] (w : AbsoluteValue K ℝ), IsNonarchimedean (⇑w : K → ℝ) → ∀ {ι : Type} (s : Finset ι) (f : ι → K) {c : ℝ}, (0 : ℝ) ≤ c → (∀ i ∈ s, (w : K → ℝ) (f i) ≤ c) → (w : K → ℝ) (∑ i ∈ s, f i) ≤ c :=
  fun w hw _ s f _ hc h => sum_le_of_nonarch w hw s f hc h
end GlobalTheory.NonarchimedeanSumBound
