-- Prove2me | solution 1 for ThreePrimes.exists_norm_S_sub_major_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:28:34.41923+00:00
-- url     : https://prove2.me/submissions/8958b685-6953-4b2e-a4da-8d4fbd43c0c0

import Mathlib
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Theorems.hex_c5.hex_ac.Thm_ThreePrimes_norm_S_sub_major_le
import Theorems.hex_ba.hex_be.Thm_ThreePrimes_exists_psiMod_uniform

open Finset ArithmeticFunction ElliottHalberstam Filter Asymptotics
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution (hPNT : PNTStatement) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, IsCoprime a q → ∀ β : ℝ,
      ‖S N (a / q + β) - (((μ q : ℤ) : ℂ) / q.totient) * T N β‖ ≤
        q.totient * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * |β| * N)) +
          q * Real.log N := by
  obtain ⟨C, hC, N₀, h⟩ := exists_psiMod_uniform hPNT hA
  refine ⟨C, hC, N₀, fun N hN q hq a ha β ↦ ?_⟩
  exact norm_S_sub_major_le (by omega) ha N β (fun b hb m hm ↦
    h N hN q hq b (mem_filter.1 hb).2 m hm)
