-- Prove2me | solution 1 for LefebvreVariations.andrica_maximal_gap_table_mid_between_1e12_1e15
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-28T17:31:13.983982+00:00
-- url     : https://prove2.me/submissions/eacaa433-2bc1-4113-8b74-09a9f2865929
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_9a.hex_a3.Thm_LefebvreVariations_andrica_maximal_gap_table_mid_below_1e12
import Theorems.hex_35.hex_33.Thm_LefebvreVariations_andrica_maximal_gap_table_mid_between_1e12_1e15_low
import Theorems.hex_b6.hex_f9.Thm_LefebvreVariations_andrica_maximal_gap_table_mid_between_1e12_1e15_middle
import Theorems.hex_37.hex_49.Thm_LefebvreVariations_andrica_maximal_gap_table_mid_between_1e12_1e15_high

set_option autoImplicit false

namespace LefebvreVariations

/-- Rows 50--60 of the first-occurrence maximal-gap table, the block whose
starting primes lie between `10^12` and `10^15`. -/
def betweenRows : List (ℕ × ℕ) := [
    (1346294310749, 582),
    (1408695493609, 588),
    (1968188556461, 602),
    (2614941710599, 652),
    (7177162611713, 674),
    (13829048559701, 716),
    (19581334192423, 766),
    (42842283925351, 778),
    (90874329411493, 804),
    (171231342420521, 806),
    (218209405436543, 906),
]

/-- Every starting prime in this block is at most `218209405436543`. -/
theorem betweenRows_start_le (r : ℕ × ℕ) (hr : r ∈ betweenRows) :
    r.1 ≤ 218209405436543 := by
  have h : betweenRows.all (fun r => decide (r.1 ≤ 218209405436543)) = true := by
    decide
  have := List.all_eq_true.mp h r hr
  simpa using this

/-- Every gap bound in this block is at least `582`. -/
theorem betweenRows_gap_ge (r : ℕ × ℕ) (hr : r ∈ betweenRows) :
    582 ≤ r.2 := by
  have h : betweenRows.all (fun r => decide (582 ≤ r.2)) = true := by
    decide
  have := List.all_eq_true.mp h r hr
  simpa using this

end LefebvreVariations

theorem solution :
    ∀ r ∈ ([
    (1346294310749, 582),
    (1408695493609, 588),
    (1968188556461, 602),
    (2614941710599, 652),
    (7177162611713, 674),
    (13829048559701, 716),
    (19581334192423, 766),
    (42842283925351, 778),
    (90874329411493, 804),
    (171231342420521, 806),
    (218209405436543, 906),
    ] : List (ℕ × ℕ)),
      ∀ n : ℕ, Nat.nth Nat.Prime n < r.1 →
        Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n < r.2 := by
  intro r hr n hn
  have hmem : r ∈ LefebvreVariations.betweenRows := by
    simpa [LefebvreVariations.betweenRows] using hr
  have hstart : r.1 ≤ 218209405436543 :=
    LefebvreVariations.betweenRows_start_le r hmem
  have hgapge : 582 ≤ r.2 := LefebvreVariations.betweenRows_gap_ge r hmem
  have hp_lt_top : Nat.nth Nat.Prime n < 218209405436543 := lt_of_lt_of_le hn hstart
  by_cases h0 : Nat.nth Nat.Prime n < 738832927927
  · -- Below the last row of the `< 10^12` block: the gap is `< 540`.
    have hbase := LefebvreVariations.andrica_maximal_gap_table_mid_below_1e12
      (738832927927, 540) (by decide) n h0
    omega
  · have h0' : 738832927927 ≤ Nat.nth Nat.Prime n := by omega
    by_cases h1 : Nat.nth Nat.Prime n < 2614941710599
    · exact LefebvreVariations.andrica_maximal_gap_table_mid_between_1e12_1e15_low
        r hr n h0' h1 hn
    · have h1' : 2614941710599 ≤ Nat.nth Nat.Prime n := by omega
      by_cases h2 : Nat.nth Nat.Prime n < 42842283925351
      · exact LefebvreVariations.andrica_maximal_gap_table_mid_between_1e12_1e15_middle
          r hr n h1' h2 hn
      · have h2' : 42842283925351 ≤ Nat.nth Nat.Prime n := by omega
        exact LefebvreVariations.andrica_maximal_gap_table_mid_between_1e12_1e15_high
          r hr n h2' hp_lt_top hn
