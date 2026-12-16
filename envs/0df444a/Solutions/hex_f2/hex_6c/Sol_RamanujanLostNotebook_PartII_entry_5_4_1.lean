-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_5_4_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:31:03.147814+00:00
-- url     : https://prove2.me/submissions/2b9b3773-d68c-4cf4-8a56-2d7cd5e078e6

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_66.hex_38.Def_RNotes_PartII_Chapter05_Entry_5_4_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_5_4_1`

Title: Branch-independent partial theta identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.4.1, p. 107, eq. (5.4.1).
Follows from: `RNotes.PartII.Chapter05.Entry_5_4_1.identity`. rnote proves, on sourceDomain (a <> 0, a <> -1, norm q < 1), the cleared identity (1+a) * leftSeries a q = rightSeries a q, where leftTerm = (-1)^n (-aq;q)_n (-q/a;q)_n / (q^(n+1);q)_(n+1) * q^(n(n+1)/2) (triangular n) and rightTerm = (-1)^n (a^(n+1) + a^(-n)) q^(n(n+1)), the same terms as the node. Summability of both series is proved separately: `Entry_5_4_1.leftTerm_summable` and
`Entry_5_4_1.rightTerm_summable`, both on sourceDomain. The node's HasSum to (sum right)/(1+a) follows by dividing the identity by 1+a (a <> -1 is a node hypothesis), and its Summable conjunct is rightTerm_summable.
Difference: rnote states (1+a)*left = right; the node states HasSum of the left series to right/(1+a) (division by 1+a, which is nonzero by the node's ha1).
Difference: rnote's exponent is RNotesQseries.triangular n; the node writes n*(n+1)/2 in naturals (equal).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) (ha1 : a ≠ -1) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-a * q) q n * qPoch (-q / a) q n /
        qPoch (q ^ (n + 1)) q (n + 1) * q ^ (n * (n + 1) / 2))
      ((∑' n : ℕ, (-1 : ℂ) ^ n * (a ^ (n + 1) + (a⁻¹) ^ n) *
        q ^ (n * (n + 1))) / (1 + a)) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * (a ^ (n + 1) + (a⁻¹) ^ n) * q ^ (n * (n + 1))) := by
  have htermL : (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-a * q) q n * qPoch (-q / a) q n /
      qPoch (q ^ (n + 1)) q (n + 1) * q ^ (n * (n + 1) / 2))
      = fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_4_1.leftTerm a q n := by
    funext n
    unfold RNotes.PartII.Chapter05.Entry_5_4_1.leftTerm
    simp only [qPoch_eq_finiteQPoch, RNotesQseries.triangular]
  have htermR : (fun n : ℕ => (-1 : ℂ) ^ n * (a ^ (n + 1) + (a⁻¹) ^ n) *
      q ^ (n * (n + 1)))
      = fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_4_1.rightTerm a q n := by
    funext n
    unfold RNotes.PartII.Chapter05.Entry_5_4_1.rightTerm
    rfl
  have hsumR : Summable (fun n : ℕ => (-1 : ℂ) ^ n * (a ^ (n + 1) + (a⁻¹) ^ n) *
      q ^ (n * (n + 1))) := by
    rw [htermR]
    exact RNotes.PartII.Chapter05.Entry_5_4_1.rightTerm_summable a q ⟨ha, ha1, hq⟩
  have hval : HasSum (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-a * q) q n * qPoch (-q / a) q n /
      qPoch (q ^ (n + 1)) q (n + 1) * q ^ (n * (n + 1) / 2))
      ((∑' n : ℕ, (-1 : ℂ) ^ n * (a ^ (n + 1) + (a⁻¹) ^ n) *
        q ^ (n * (n + 1))) / (1 + a)) := by
    rw [htermL, htermR]
    change HasSum (fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_4_1.leftTerm a q n)
      (RNotes.PartII.Chapter05.Entry_5_4_1.rightSeries a q / (1 + a))
    have h1a : (1 + a : ℂ) ≠ 0 := by
      intro h
      apply ha1
      linear_combination h
    have hdiv : RNotes.PartII.Chapter05.Entry_5_4_1.rightSeries a q / (1 + a) =
        RNotes.PartII.Chapter05.Entry_5_4_1.leftSeries a q := by
      rw [div_eq_iff h1a]
      rw [mul_comm]
      exact (RNotes.PartII.Chapter05.Entry_5_4_1.identity a q ⟨ha, ha1, hq⟩).symm
    rw [hdiv]
    exact (RNotes.PartII.Chapter05.Entry_5_4_1.leftTerm_summable a q ⟨ha, ha1, hq⟩).hasSum
  exact ⟨hval, hsumR⟩
