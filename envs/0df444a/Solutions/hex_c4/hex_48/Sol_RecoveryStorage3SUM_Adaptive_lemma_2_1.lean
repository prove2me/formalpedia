-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:37:41.444268+00:00
-- url     : https://prove2.me/submissions/20dfd531-132b-43b6-8a79-b5f7bab1a616

import Mathlib
import Theorems.hex_e1.hex_60.Thm_RecoveryStorage3SUM_FFT_congPipeline_ram
import Theorems.hex_9a.hex_8c.Thm_RecoveryStorage3SUM_FFT_congPipeline_correct
import Definitions.hex_59.hex_01.Def_RecoveryStorage3SUM_Adaptive_Construction

set_option autoImplicit false

open MatroidSensOracle RecoveryStorage3SUM.Adaptive in
theorem solution (H κ : ℕ) :
    ∃ (b : ℕ) (P : List Instr) (C : ℝ), 0 < b ∧ 0 < C ∧
      ∀ (n p : ℕ) (as bs : List ℤ), 1 ≤ p → (p : ℤ) ≤ (H : ℤ) * ((n : ℤ) + 2) ^ κ →
        as.Nodup → bs.Nodup → as.length ≤ n → bs.length ≤ n →
        (∀ a ∈ as, PolyBounded H κ n a) → (∀ b' ∈ bs, PolyBounded H κ n b') →
        ∀ ω : Coins, ∃ m,
          exec P ω ⌈C * ((n : ℝ) + (p : ℝ) * Real.log ((p : ℝ) + 1))⌉₊ 0 0
              (loadWords (wordWidth b n)
                ((p : ℤ) :: (as.length : ℤ) :: (bs.length : ℤ) :: (as ++ bs))) = some m ∧
            ∀ r < p, (m (r : ℤ)).toNat = congCount as.toFinset bs.toFinset p r := by
  obtain ⟨b, P, C, hb, hC, h⟩ := RecoveryStorage3SUM.FFT.congPipeline_ram H κ
  refine ⟨b, P, C, hb, hC, ?_⟩
  intro n p as bs hp hpH has hbs han hbn hA hB ω
  obtain ⟨m, hm, hr⟩ := h n p as bs hp hpH han hbn hA hB ω
  refine ⟨m, hm, fun r hrp => ?_⟩
  rw [hr r hrp, RecoveryStorage3SUM.FFT.congPipeline_correct (max as.length bs.length) p as bs hp has hbs
    (le_max_left _ _) (le_max_right _ _) r hrp]
  simp
