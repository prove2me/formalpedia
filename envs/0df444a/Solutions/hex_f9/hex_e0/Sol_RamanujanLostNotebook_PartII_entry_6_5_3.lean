-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_6_5_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:34:46.561131+00:00
-- url     : https://prove2.me/submissions/5b42d18e-f681-401f-b956-5dee6fd3cf94

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_d8.hex_f6.Def_RNotes_PartII_Chapter06_Entry_6_5_3_Proof
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_6_5_3`

Title: Euler variation with a free parameter.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.5.3, p. 140.
Follows from: `RNotes.PartII.Chapter06.Entry_6_5_3_Proof.entry`. rnote proves `Entry_6_5_3.literalStatement` under printedDomain (|q|<1, a arbitrary) and LiteralAdmissible ((-q;q)_n and (aq;q^2)_n nonzero for all n and (aq;q^2)_inf nonzero), exactly the node's hden1 to hden3. Same series: sum q^n/((-q;q)_n (aq;q^2)_n) = 2 sum a^n q^(2n^2)/(aq;q^2)_n - ((q;q^2)_inf/(aq;q^2)_inf) sum (-1)^n (q;q^2)_n a^n q^(n^2). Summability: leftTerm_summable, firstRightTerm_summable
(Entry_6_5_3_Proof) and secondRightTerm_summable (Entry_6_5_3_Fubini). Pole-safe correctedIdentity for all a also proved. The proof uses the finite triangular identity of Lemma 6.5.2 (Entry_6_5_3_Finite).
Difference: Definitions: rnote uses Upstream.finiteQPoch (an abbreviation of RNotesQseries.qPoch, the finite product over k < n of (1 - a q^k)) and RNotes.qPochhammerInfinity (tprod of the same factors) where the node uses qPoch and qPochInf; the translation is by unfolding.
Difference: Multipliable conjuncts are not stated in rnote's theorem.
-/
namespace RamanujanLostNotebook.PartII

open RNotes
open RNotes.PartII.Chapter06

private lemma qPoch_prod_form : ∀ (x y : ℂ) (m : ℕ),
    RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
  intro x y m
  induction m with
  | zero => simp [RNotesQseries.qPoch_zero]
  | succ m ih => rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]

private lemma qPoch_eq_finite : ∀ (x y : ℂ) (m : ℕ),
    qPoch x y m = RNotes.Upstream.finiteQPoch x y m := by
  intro x y m
  change qPoch x y m = RNotesQseries.qPoch x y m
  rw [qPoch_prod_form]
  rfl

private lemma qPochInf_eq (a q : ℂ) :
    qPochInf a q = RNotes.qPochhammerInfinity a q := by
  simp [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
open RNotes
open RNotes.PartII.Chapter06
theorem solution (q a : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch (-q) q k ≠ 0)
    (hden2 : ∀ k : ℕ, qPoch (a * q) (q ^ 2) k ≠ 0)
    (hden3 : (qPochInf (a * q) (q ^ 2)) ≠ 0) :
    (Summable (fun n : ℕ => ((q ^ n) / ((qPoch (-q) q n) * (qPoch (a * q) (q ^ 2) n))))) ∧
    (Summable (fun n : ℕ => (((a ^ n) * (q ^ ((2 * n) * n))) / (qPoch (a * q) (q ^ 2) n)))) ∧
    (Summable (fun n : ℕ => (((((-1) ^ n) * (qPoch q (q ^ 2) n)) * (a ^ n)) * (q ^ (n * n))))) ∧
    (Multipliable (fun k : ℕ => 1 - q * (q ^ 2) ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (a * q) * (q ^ 2) ^ k)) ∧
    ((∑' n : ℕ, ((q ^ n) / ((qPoch (-q) q n) * (qPoch (a * q) (q ^ 2) n)))) = ((2 * (∑' n : ℕ, (((a ^ n) * (q ^ ((2 * n) * n))) / (qPoch (a * q) (q ^ 2) n)))) - (((qPochInf q (q ^ 2)) / (qPochInf (a * q) (q ^ 2))) * (∑' n : ℕ, (((((-1) ^ n) * (qPoch q (q ^ 2) n)) * (a ^ n)) * (q ^ (n * n))))))) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hreg : RNotes.PartII.Chapter06.Entry_6_5_3.LiteralAdmissible a q := by
    refine ⟨?_, ?_, ?_⟩
    · intro n
      have h := hden1 n
      rw [qPoch_eq_finite] at h
      exact h
    · intro n
      have h := hden2 n
      rw [qPoch_eq_finite] at h
      exact h
    · have h := hden3
      rw [qPochInf_eq] at h
      exact h
  have h1 : Summable (fun n : ℕ =>
      q ^ n / (qPoch (-q) q n * qPoch (a * q) (q ^ 2) n)) := by
    have h := RNotes.PartII.Chapter06.Entry_6_5_3_Proof.leftTerm_summable a q hq hreg
    apply h.congr
    intro n
    simp only [RNotes.PartII.Chapter06.Entry_6_5_3.leftTerm, qPoch_eq_finite]
  have h2 : Summable (fun n : ℕ =>
      (a ^ n * q ^ ((2 * n) * n)) / qPoch (a * q) (q ^ 2) n) := by
    have h := RNotes.PartII.Chapter06.Entry_6_5_3_Proof.firstRightTerm_summable a q hq hreg
    apply h.congr
    intro n
    simp only [RNotes.PartII.Chapter06.Entry_6_5_3.firstRightTerm, qPoch_eq_finite]
    ring_nf
  have h3 : Summable (fun n : ℕ =>
      ((-1 : ℂ) ^ n * qPoch q (q ^ 2) n * a ^ n * q ^ (n * n))) := by
    have h := RNotes.PartII.Chapter06.Entry_6_5_3_Fubini.secondRightTerm_summable a q hq
    apply h.congr
    intro n
    simp only [RNotes.PartII.Chapter06.Entry_6_5_3.secondRightTerm, qPoch_eq_finite, pow_two]
  have h4 : Multipliable (fun k : ℕ => 1 - q * (q ^ 2) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor q (q ^ 2))
    exact (RNotes.qPochhammer_converges q (q ^ 2) hq2).multipliable
  have h5 : Multipliable (fun k : ℕ => 1 - (a * q) * (q ^ 2) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (a * q) (q ^ 2))
    exact (RNotes.qPochhammer_converges (a * q) (q ^ 2) hq2).multipliable
  have h6 : (∑' n : ℕ, (q ^ n / (qPoch (-q) q n * qPoch (a * q) (q ^ 2) n))) =
      2 * (∑' n : ℕ, ((a ^ n * q ^ ((2 * n) * n)) / qPoch (a * q) (q ^ 2) n)) -
        ((qPochInf q (q ^ 2) / qPochInf (a * q) (q ^ 2)) *
          (∑' n : ℕ, ((-1 : ℂ) ^ n * qPoch q (q ^ 2) n * a ^ n * q ^ (n * n)))) := by
    have hp := RNotes.PartII.Chapter06.Entry_6_5_3_Proof.entry a q hq hreg
    unfold RNotes.PartII.Chapter06.Entry_6_5_3.literalStatement at hp
    have hleft : (∑' n : ℕ, (q ^ n / (qPoch (-q) q n * qPoch (a * q) (q ^ 2) n))) =
        RNotes.PartII.Chapter06.Entry_6_5_3.leftSeries a q := by
      unfold RNotes.PartII.Chapter06.Entry_6_5_3.leftSeries
      apply tsum_congr
      intro n
      simp only [RNotes.PartII.Chapter06.Entry_6_5_3.leftTerm, qPoch_eq_finite]
    have hfirst : (∑' n : ℕ, ((a ^ n * q ^ ((2 * n) * n)) / qPoch (a * q) (q ^ 2) n)) =
        RNotes.PartII.Chapter06.Entry_6_5_3.firstRightSeries a q := by
      unfold RNotes.PartII.Chapter06.Entry_6_5_3.firstRightSeries
      apply tsum_congr
      intro n
      simp only [RNotes.PartII.Chapter06.Entry_6_5_3.firstRightTerm, qPoch_eq_finite]
      ring_nf
    have hsecond : (∑' n : ℕ, ((-1 : ℂ) ^ n * qPoch q (q ^ 2) n * a ^ n * q ^ (n * n))) =
        RNotes.PartII.Chapter06.Entry_6_5_3.secondRightSeries a q := by
      unfold RNotes.PartII.Chapter06.Entry_6_5_3.secondRightSeries
      apply tsum_congr
      intro n
      simp only [RNotes.PartII.Chapter06.Entry_6_5_3.secondRightTerm, qPoch_eq_finite, pow_two]
    rw [hleft, hfirst, hsecond]
    rw [hp]
    simp only [RNotes.PartII.Chapter06.Entry_6_5_3.rightProductRatio, qPochInf_eq]
  exact ⟨h1, h2, h3, h4, h5, h6⟩
