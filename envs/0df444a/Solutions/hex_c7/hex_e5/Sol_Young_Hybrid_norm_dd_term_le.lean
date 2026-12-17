-- Prove2me | solution 1 for Young.Hybrid.norm_dd_term_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:35.524488+00:00
-- url     : https://prove2.me/submissions/8a85d034-1d4f-4b27-872a-201f7bde5424

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_ab.hex_8f.Thm_Young_Hybrid_norm_dd_le
import Mathlib

/-!
# Polynomial growth of Dirichlet series with periodic coefficients (Theorem 1.5, stage B)

Let `f : ℕ → ℂ` be `N`-periodic with `Σ_{k=1}^N f(k) = 0`. Write `S(n) = Σ_{k ≤ n} f(k)`,
`c₀ = (1/N) Σ_{j=1}^N S(j)` and `T(n) = Σ_{j ≤ n} (S(j) - c₀)`. Both `S` and `T` are periodic,
hence bounded. Summing by parts twice,
`Σ f(n) n^{-s} = c₀ + Σ_n T(n) (n^{-s} - 2(n+1)^{-s} + (n+2)^{-s})` for `Re s > 1`
(`LSeries_eq_c0_add`), and the right side is holomorphic on `Re s > -1`, where the second difference
is `≪ |s||s+1| n^{-Re s - 2}`. Hence the continuation is `≪ 1 + |s||s+1|` on `Re s ≥ -1/2`.
-/

open Finset Complex

namespace Young.Hybrid

section Periodic

variable {N : ℕ} (f : ℕ → ℂ)









variable {f}









end Periodic

/-! ### The second summation by parts -/









variable {f : ℕ → ℂ}

theorem pT_zero (N : ℕ) : pT f N 0 = 0 := by simp [pT]











/-! ### The second difference is small -/







/-! ### The continuation and its growth -/













/-! ### Dirichlet `L`-functions -/





/-! ### The Riemann zeta function, through `η(s) = (1 - 2^{1-s}) ζ(s)` -/















end Young.Hybrid



open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

theorem solution {N : ℕ} {MT : ℝ} (hT : ∀ n, ‖pT f N n‖ ≤ MT) {z : ℂ} {δ R : ℝ}
    (hδ : 0 < δ) (hz1 : -1 + δ ≤ z.re) (hzR : ‖z‖ ≤ R) (n : ℕ) :
    ‖pT f N n * dd z n‖ ≤ MT * (R * (R + 1)) * (n : ℝ) ^ (-1 - δ) := by
  have hMT : 0 ≤ MT := (norm_nonneg _).trans (hT 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pT_zero, Real.zero_rpow (show (-1 - δ : ℝ) ≠ 0 by linarith)]
  · rw [norm_mul]
    have hd := norm_dd_le (s := z) (by linarith) hn
    have h1 : ‖z + 1‖ ≤ R + 1 := (norm_add_le _ _).trans (by simp; linarith)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (n : ℝ) ^ (-z.re - 2) ≤ (n : ℝ) ^ (-1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc ‖pT f N n‖ * ‖dd z n‖ ≤ MT * (‖z‖ * ‖z + 1‖ * (n : ℝ) ^ (-z.re - 2)) :=
          mul_le_mul (hT n) hd (norm_nonneg _) hMT
      _ ≤ MT * (R * (R + 1) * (n : ℝ) ^ (-1 - δ)) := by
          have hR0 : 0 ≤ R := (norm_nonneg _).trans hzR
          exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hzR h1 (norm_nonneg _) hR0) h2
            (by positivity) (mul_nonneg hR0 (by linarith))) hMT
      _ = _ := by ring
