-- Prove2me | Theorems.hex_27.hex_28.Thm_LefebvreLemmas_comb_exists_subset_sum_dvd
-- name    : LefebvreLemmas.comb_exists_subset_sum_dvd
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:24.508652+00:00
-- url     : https://prove2.me/theorems/2728cd10-11d2-5893-879a-219304a87e81
-- title:
--   Subset sum dvd
-- statement:
--   For every $n \ge 1$ and integers $a_0,\dots,a_{n-1}$ there is a nonempty $S \subseteq \{0,\dots,n-1\}$ with $n \mid \sum_{i\in S} a_i$ (the proof produces a block of consecutive indices).
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_exists_subset_sum_dvd (n : ℕ) (hn : 0 < n) (a : Fin n → ℤ) :
    ∃ s : Finset (Fin n), s.Nonempty ∧ (n : ℤ) ∣ ∑ i ∈ s, a i := by sorry
end LefebvreLemmas
