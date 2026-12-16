-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_3_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:56:17.982969+00:00
-- url     : https://prove2.me/submissions/fda36b56-46fa-46d2-9428-011271939d1f

import Definitions.hex_d0.hex_77.Def_RamanujanLostNotebook_PartII_ch03_ch03F
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_d2.hex_49.Def_RNotes_P2M_PartII_entry_3_3_3_aux
import Definitions.hex_73.hex_c4.Def_RNotes_PartII_Chapter03_Entry_3_3_3
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_3_3`

Title: Bilateral F quotient and Lambert tails.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.3.3, p. 57, eq. (3.3.6).
Follows from: `RNotes.PartII.Chapter03.Entry_3_3_3.correctedIdentity`. rnote proves thetaNumerator/thetaDenominator = 1/(n+1) + firstSeries + secondSeries under correctedDomain, denominator admissibility and r^2 = a b.
Difference: Summability of the F-series is not exported; it follows from F_eq_theta and the Foundation theta summability lemma.
Difference: Summability of the Lambert-type tails is not exported, and the node's single-tsum shape needs some glue.
Difference: Theta denominator nonvanishing is thetaDenominator_ne_zero.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b u r : ℂ)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hu : u ≠ 0)
    (hu1 : u + 1 ≠ 0) (hr : r ^ 2 = a * b)
    (hfin : ∀ n : ℕ,
      u + (a * b) ^ (n + 1) ≠ 0 ∧
      1 + u * (a * b) ^ (n + 1) ≠ 0)
    (hden : u * ch03F r (-(b / r)) * ch03F r (u * r) ≠ 0) :
    Summable (fun z : ℤ => r ^ (z ^ 2) * (u * (b / r)) ^ z) ∧
    Summable (fun z : ℤ => r ^ (z ^ 2) * (-(b / r)) ^ z) ∧
    Summable (fun z : ℤ => r ^ (z ^ 2) * (u * r) ^ z) ∧
    Summable (fun n : ℕ =>
      a ^ (n + 1) / (u + (a * b) ^ (n + 1)) +
      b ^ (n + 1) / (1 + u * (a * b) ^ (n + 1))) ∧
    (ch03F r (u * (b / r)) * qPochInf (a * b) (a * b) ^ 3) /
        (u * ch03F r (-(b / r)) * ch03F r (u * r)) =
      1 / (u + 1) + ∑' n : ℕ,
        (a ^ (n + 1) / (u + (a * b) ^ (n + 1)) +
         b ^ (n + 1) / (1 + u * (a * b) ^ (n + 1))) := by
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have hr0 : r ≠ 0 := by
    intro hz
    apply hab0
    rw [← hr, hz]
    simp
  have hab : ‖a * b‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) ha hb.le
  have h2 : ‖r ^ 2‖ < 1 := by rw [hr]; exact hab
  have hbr : b / r ≠ 0 := div_ne_zero hb0 hr0
  have h : RNotes.PartII.Chapter03.Entry_3_3_2.correctedDomain a b u :=
    ⟨ha, hb, ha0, hb0, hu⟩
  have hden' : RNotes.PartII.Chapter03.Entry_3_3_2.DenominatorAdmissible a b u :=
    denominatorAdmissible_333 a b u hu hfin
  exact ⟨summable_theta_333 r (u * (b / r)) hr0 (mul_ne_zero hu hbr) h2,
    summable_theta_333 r (-(b / r)) hr0 (neg_ne_zero.mpr hbr) h2,
    summable_theta_333 r (u * r) hr0 (mul_ne_zero hu hr0) h2,
    (firstTerm_summable_333 a b u h hden' hu1).add (secondTerm_summable_333 a b u h hden' hu1),
    identity_333 a b u r h hden' hu1 hr⟩
