-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_7_14
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:30:23.716725+00:00
-- url     : https://prove2.me/submissions/a924cf78-ba7a-4f88-a8e6-90ae539b1396

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_83.hex_28.Def_RNotes_PartII_Chapter01_Entry_1_7_14
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_7_14`

Title: Lebesgue series for a phi quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.14, p. 38, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_7_14.identity`. `Entry_1_7_14.identity`: leftSeries q = phiNeg(q^2)/phiNeg q on ‖q‖<1.
Difference: phiNeg vs `thetaPhi` translation as in Entry 1.7.4.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (-1) q n * q ^ (n * (n + 1) / 2) / qPoch q q n) ∧
    (∑' n : ℕ, qPoch (-1) q n * q ^ (n * (n + 1) / 2) / qPoch q q n) =
      thetaPhi (-(q ^ 2)) / thetaPhi (-q) := by
  have hterm : (fun n : ℕ => qPoch (-1) q n * q ^ (n * (n + 1) / 2) / qPoch q q n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_14.leftTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_7_14.leftTerm
    simp only [qPoch_eq_finiteQPoch, RNotesQseries.triangular]
  have hsum : Summable (fun n : ℕ => qPoch (-1) q n * q ^ (n * (n + 1) / 2) / qPoch q q n) := by
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-1) q hq
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
        (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hbase : Summable (fun n : ℕ => (C * D) * ‖q‖ ^ (n * (n + 1) / 2)) := by
      simpa [RNotesQseries.triangular] using
        (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
          1 q (by norm_num) hq).mul_left (C * D)
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, norm_mul, norm_pow]
    have hr : 0 ≤ ‖q‖ ^ (n * (n + 1) / 2) := pow_nonneg (norm_nonneg q) _
    have h1 : ‖q‖ ^ (n * (n + 1) / 2) *
        ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ ≤
        ‖q‖ ^ (n * (n + 1) / 2) * D :=
      mul_le_mul_of_nonneg_left (hD n) hr
    calc
      ‖RNotes.Upstream.finiteQPoch (-1) q n‖ * ‖q‖ ^ (n * (n + 1) / 2) *
          ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖
          = ‖RNotes.Upstream.finiteQPoch (-1) q n‖ *
              (‖q‖ ^ (n * (n + 1) / 2) *
                ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖) := by ring
      _ ≤ C * (‖q‖ ^ (n * (n + 1) / 2) * D) :=
            mul_le_mul (hC n) h1 (mul_nonneg hr (norm_nonneg _)) hC0
      _ = (C * D) * ‖q‖ ^ (n * (n + 1) / 2) := by ring
  have hval : (∑' n : ℕ, qPoch (-1) q n * q ^ (n * (n + 1) / 2) / qPoch q q n)
      = thetaPhi (-(q ^ 2)) / thetaPhi (-q) := by
    rw [hterm]
    change RNotes.PartII.Chapter01.Entry_1_7_14.leftSeries q =
      thetaPhi (-(q ^ 2)) / thetaPhi (-q)
    rw [RNotes.PartII.Chapter01.Entry_1_7_14.identity q hq]
    simp only [RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg,
      ← thetaPhi_eq_ramanujanTheta]
  exact ⟨hsum, hval⟩
