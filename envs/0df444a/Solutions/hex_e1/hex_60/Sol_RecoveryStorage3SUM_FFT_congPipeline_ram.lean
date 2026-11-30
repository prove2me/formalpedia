-- Prove2me | solution 1 for RecoveryStorage3SUM.FFT.congPipeline_ram
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:03:12.96005+00:00
-- url     : https://prove2.me/submissions/8af77602-30fc-4329-8242-e1a788db0d55

import Mathlib
import Definitions.hex_bd.hex_37.Def_RecoveryStorage3SUM_W2C

set_option autoImplicit false

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FFT in
theorem solution (H κ : ℕ) :
    ∃ (b : ℕ) (P : List Instr) (C : ℝ), 0 < b ∧ 0 < C ∧
      ∀ (n p : ℕ) (as bs : List ℤ), 1 ≤ p → (p : ℤ) ≤ (H : ℤ) * ((n : ℤ) + 2) ^ κ →
        as.length ≤ n → bs.length ≤ n →
        (∀ a ∈ as, PolyBounded H κ n a) → (∀ b' ∈ bs, PolyBounded H κ n b') →
        ∀ ω : Coins, ∃ m,
          exec P ω ⌈C * ((n : ℝ) + (p : ℝ) * Real.log ((p : ℝ) + 1))⌉₊ 0 0
              (loadWords (wordWidth b n)
                ((p : ℤ) :: (as.length : ℤ) :: (bs.length : ℤ) :: (as ++ bs))) = some m ∧
            ∀ r < p, (m (r : ℤ)).toNat = (congPipeline (max as.length bs.length) p as bs r).toNat :=
  congPipeline_ram_W2 H κ
