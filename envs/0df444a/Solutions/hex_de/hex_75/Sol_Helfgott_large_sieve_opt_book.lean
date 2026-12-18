-- Prove2me | solution 1 for Helfgott.large_sieve_opt_book
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T04:27:03.799421+00:00
-- url     : https://prove2.me/submissions/46f38ed2-03d3-4b0d-ac19-0743ac5f6c14

import Mathlib
import Definitions.hex_af.hex_80.Def_V2T3_Decomposition
import Theorems.hex_86.hex_7a.Thm_Helfgott_large_sieve_opt_core

open Real Finset MeasureTheory

theorem solution {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * TernaryGoldbach.e (α r * n)‖ ^ 2 ≤
      ((N : ℝ) - 1 + δ⁻¹) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  simpa [TernaryGoldbach.e] using Helfgott.large_sieve_opt_core s α hδ hδ1 hsep M N a
