-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_5_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:54:59.620255+00:00
-- url     : https://prove2.me/submissions/30658ef3-ee75-4db0-b21e-bff6958da730

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_12.hex_85.Def_RNotes_PartII_Chapter01_Entry_1_5_3
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_5_3`

Title: Alternating triangular series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.5.3, p. 23, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_5_3.identity`. `Entry_1_5_3.identity`: (q;q^2)_infty * sum q^(2n^2+n)/(q^2;q^2)_n = sum (-1)^n q^(n(n+1)/2)/(q^2;q^2)_n on ‖q‖<1.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (2 * n ^ 2 + n) / qPoch (q ^ 2) (q ^ 2) n) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) ∧
    qPochInf q (q ^ 2) * (∑' n : ℕ, q ^ (2 * n ^ 2 + n) / qPoch (q ^ 2) (q ^ 2) n) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) := by
  have htermL : (fun n : ℕ => q ^ (2 * n ^ 2 + n) / qPoch (q ^ 2) (q ^ 2) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_5_3.leftTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_5_3.leftTerm
    simp only [qPoch_eq_finiteQPoch]
  have htermR : (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) /
      qPoch (q ^ 2) (q ^ 2) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_5_3.rightTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_5_3.rightTerm
    simp only [qPoch_eq_finiteQPoch, RNotesQseries.triangular]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨D, hD⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q ^ 2) (q ^ 2) hq2
      (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2)
  have hsum_sq : Summable (fun n : ℕ => ‖q‖ ^ (n ^ 2)) := by
    have hmax : Summable (fun n : ℕ => max 1 ‖q‖ * ‖q‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (max 1 ‖q‖)
    refine Summable.of_nonneg_of_le ?_ ?_ hmax
    · intro n
      positivity
    · intro n
      have hn_sq : n ≤ n ^ 2 := by nlinarith
      calc
        ‖q‖ ^ (n ^ 2) ≤ ‖q‖ ^ n := pow_le_pow_of_le_one (norm_nonneg q) hq.le hn_sq
        _ ≤ max 1 ‖q‖ * ‖q‖ ^ n := by
              have hmax1 : (1 : ℝ) ≤ max 1 ‖q‖ := le_max_left _ _
              have hp : 0 ≤ ‖q‖ ^ n := pow_nonneg (norm_nonneg q) n
              calc
                ‖q‖ ^ n = 1 * ‖q‖ ^ n := by ring
                _ ≤ max 1 ‖q‖ * ‖q‖ ^ n := mul_le_mul_of_nonneg_right hmax1 hp
  have hsum_exp : Summable (fun n : ℕ => ‖q‖ ^ (2 * n ^ 2 + n)) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hsum_sq
    · intro n
      positivity
    · intro n
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  have hsumL : Summable (fun n : ℕ => q ^ (2 * n ^ 2 + n) / qPoch (q ^ 2) (q ^ 2) n) := by
    have hbase : Summable (fun n : ℕ => D * ‖q‖ ^ (2 * n ^ 2 + n)) :=
      hsum_exp.mul_left D
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, norm_mul, norm_pow]
    calc
      ‖q‖ ^ (2 * n ^ 2 + n) * ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖
          = ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ *
              ‖q‖ ^ (2 * n ^ 2 + n) := by ring
      _ ≤ D * ‖q‖ ^ (2 * n ^ 2 + n) :=
            mul_le_mul_of_nonneg_right (hD n) (pow_nonneg (norm_nonneg q) _)
  have hsumR : Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) /
      qPoch (q ^ 2) (q ^ 2) n) := by
    rw [htermR]
    unfold RNotes.PartII.Chapter01.Entry_1_5_3.rightTerm
    have hbase0 : Summable (fun n : ℕ => ‖q‖ ^ (RNotesQseries.triangular n)) := by
      simpa [norm_pow] using
        (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
          1 q (by norm_num) hq)
    have hbase : Summable (fun n : ℕ =>
        D * ‖q‖ ^ (RNotesQseries.triangular n)) := hbase0.mul_left D
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
    calc
      ‖q‖ ^ (RNotesQseries.triangular n) *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖
          = ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ *
              ‖q‖ ^ (RNotesQseries.triangular n) := by ring
      _ ≤ D * ‖q‖ ^ (RNotesQseries.triangular n) :=
            mul_le_mul_of_nonneg_right (hD n) (pow_nonneg (norm_nonneg q) _)
  have hval : qPochInf q (q ^ 2) *
      (∑' n : ℕ, q ^ (2 * n ^ 2 + n) / qPoch (q ^ 2) (q ^ 2) n) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) := by
    rw [htermL, htermR]
    change qPochInf q (q ^ 2) * RNotes.PartII.Chapter01.Entry_1_5_3.leftSeries q =
      RNotes.PartII.Chapter01.Entry_1_5_3.rightSeries q
    have hinf : qPochInf q (q ^ 2) = RNotes.qPochhammerInfinity q (q ^ 2) := rfl
    rw [hinf]
    rw [RNotes.PartII.Chapter01.Entry_1_5_3.identity q hq]
  exact ⟨hsumL, hsumR, hval⟩
