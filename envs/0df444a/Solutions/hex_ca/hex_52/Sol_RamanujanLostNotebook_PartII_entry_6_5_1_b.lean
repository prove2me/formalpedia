-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_6_5_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:33:41.817667+00:00
-- url     : https://prove2.me/submissions/c00228db-09e7-4136-b8da-22768005c6a2

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_86.hex_5f.Def_RNotes_PartII_Chapter06_Entry_6_5_1_Proof
import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_6_5_1_b`

Title: Odd-length signed Euler variation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.5.1, p. 134, eq. (6.5.3).
Follows from: `RNotes.PartII.Chapter06.Entry_6_5_1.entry`. rnote proves the pair of source formulas together as the conjunction `Entry_6_5_1.part01LiteralStatement q ∧ part02LiteralStatement q` for every |q|<1 (theorem entry in Entry_6_5_1_Proof.lean, namespace Entry_6_5_1, via a = ±i specialization of Entry 6.3.2 and a complex square root). The node is the conjunct part02LiteralStatement: (6.5.3): sum q^n/(-q;q)_(2n+1) = sum q^(12n^2+5n)(1 - q^(14n+7)) + q^2 sum
q^(12n^2+11n)(1 - q^(2n+1)). The node's extra hypothesis (-q;q)_k nonzero is automatic on the disk, so only |q|<1 is needed.
Difference: rnote states a single conjunction of both formulas; take the second component.
Difference: Definitions: rnote uses Upstream.finiteQPoch (an abbreviation of RNotesQseries.qPoch, the finite product over k < n of (1 - a q^k)) and RNotes.qPochhammerInfinity (tprod of the same factors) where the node uses qPoch and qPochInf; the translation is by unfolding.
Difference: The Summable conjuncts of the node are not stated in rnote's theorem; the summability of each row is proved inside Entry_6_5_1_Proof as private lemmas (not exported).
Difference: Node hypothesis hden1 is redundant.
-/
namespace RamanujanLostNotebook.PartII

open RNotes
open RNotes.PartII.Chapter06.Entry_6_5_1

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

private lemma secondLeftTerm_summable' (q : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch (-q) q k ≠ 0) :
    Summable (fun n : ℕ => q ^ n / qPoch (-q) q (2 * n + 1)) := by
  have hinf : RNotes.qPochhammerInfinity (-q) q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-q) q hq
      (fun n => by rw [← qPoch_eq_finite]; exact hden1 n)
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q) q hq hinf
  have hscore : Summable (fun n : ℕ => ‖q‖ ^ n * C) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right C
  apply Summable.of_norm_bounded hscore
  intro n
  rw [div_eq_mul_inv, norm_mul, norm_pow]
  have hC' : ‖(qPoch (-q) q (2 * n + 1))⁻¹‖ ≤ C := by
    rw [qPoch_eq_finite]
    simpa [norm_inv] using hC (2 * n + 1)
  exact mul_le_mul rfl.le hC' (norm_nonneg _) (by positivity)

private lemma summable_quadratic_geom (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖q‖ ^ (n ^ 2)) := by
  have h := RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square 1 q (by norm_num) hq
  simpa [norm_pow] using h

private lemma summable_q_pow_quadratic_mul_one_sub (q : ℂ) (hq : ‖q‖ < 1)
    (a b c d : ℕ) (ha : 1 ≤ a) :
    Summable (fun n : ℕ => q ^ (a * n ^ 2 + b * n) * (1 - q ^ (c * n + d))) := by
  have hmajor : Summable (fun n : ℕ => 2 * ‖q‖ ^ (n ^ 2)) :=
    (summable_quadratic_geom q hq).mul_left 2
  apply Summable.of_norm_bounded hmajor
  intro n
  rw [norm_mul, norm_pow]
  have h1 : ‖q‖ ^ (a * n ^ 2 + b * n) ≤ ‖q‖ ^ (n ^ 2) := by
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    have hle : n ^ 2 ≤ a * n ^ 2 := Nat.le_mul_of_pos_left (n ^ 2) (by omega)
    exact hle.trans (Nat.le_add_right _ _)
  have h2 : ‖q‖ ^ (a * n ^ 2 + b * n) * ‖q‖ ^ (c * n + d) ≤ ‖q‖ ^ (n ^ 2) := by
    rw [← pow_add]
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    have hle1 : n ^ 2 ≤ a * n ^ 2 := Nat.le_mul_of_pos_left (n ^ 2) (by omega)
    have hle2 : a * n ^ 2 ≤ a * n ^ 2 + b * n := Nat.le_add_right _ _
    have hle3 : a * n ^ 2 + b * n ≤ a * n ^ 2 + b * n + (c * n + d) := Nat.le_add_right _ _
    exact hle1.trans (hle2.trans hle3)
  calc
    ‖q‖ ^ (a * n ^ 2 + b * n) * ‖1 - q ^ (c * n + d)‖
        ≤ ‖q‖ ^ (a * n ^ 2 + b * n) * (1 + ‖q‖ ^ (c * n + d)) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg q) _)
          calc
            ‖1 - q ^ (c * n + d)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (c * n + d)‖ := norm_sub_le _ _
            _ = 1 + ‖q‖ ^ (c * n + d) := by rw [norm_one, norm_pow]
    _ = ‖q‖ ^ (a * n ^ 2 + b * n) +
          ‖q‖ ^ (a * n ^ 2 + b * n) * ‖q‖ ^ (c * n + d) := by ring
    _ ≤ ‖q‖ ^ (n ^ 2) + ‖q‖ ^ (n ^ 2) := add_le_add h1 h2
    _ = 2 * ‖q‖ ^ (n ^ 2) := by ring

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
open RNotes
open RNotes.PartII.Chapter06.Entry_6_5_1
theorem solution (q : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch (-q) q k ≠ 0) :
    (Summable (fun n : ℕ => ((q ^ n) / (qPoch (-q) q ((2 * n) + 1))))) ∧
    (Summable (fun n : ℕ => ((q ^ (((12 * n) * n) + (5 * n))) * (1 - (q ^ ((14 * n) + 7)))))) ∧
    (Summable (fun n : ℕ => ((q ^ (((12 * n) * n) + (11 * n))) * (1 - (q ^ ((2 * n) + 1)))))) ∧
    ((∑' n : ℕ, ((q ^ n) / (qPoch (-q) q ((2 * n) + 1)))) = ((∑' n : ℕ, ((q ^ (((12 * n) * n) + (5 * n))) * (1 - (q ^ ((14 * n) + 7))))) + ((q ^ 2) * (∑' n : ℕ, ((q ^ (((12 * n) * n) + (11 * n))) * (1 - (q ^ ((2 * n) + 1)))))))) := by
  have h1 : Summable (fun n : ℕ => q ^ n / qPoch (-q) q (2 * n + 1)) :=
    secondLeftTerm_summable' q hq hden1
  have h2 : Summable (fun n : ℕ => q ^ (((12 * n) * n) + (5 * n)) * (1 - q ^ ((14 * n) + 7))) := by
    have h := summable_q_pow_quadratic_mul_one_sub q hq 12 5 14 7 (by norm_num)
    apply h.congr
    intro n
    congr 2 <;> ring
  have h3 : Summable (fun n : ℕ => q ^ (((12 * n) * n) + (11 * n)) * (1 - q ^ ((2 * n) + 1))) := by
    have h := summable_q_pow_quadratic_mul_one_sub q hq 12 11 2 1 (by norm_num)
    apply h.congr
    intro n
    congr 2 <;> ring
  have h4 : (∑' n : ℕ, q ^ n / qPoch (-q) q (2 * n + 1)) =
      (∑' n : ℕ, q ^ (((12 * n) * n) + (5 * n)) * (1 - q ^ ((14 * n) + 7))) +
        q ^ 2 * (∑' n : ℕ, q ^ (((12 * n) * n) + (11 * n)) * (1 - q ^ ((2 * n) + 1))) := by
    have hp := (RNotes.PartII.Chapter06.Entry_6_5_1.entry q hq).2
    unfold RNotes.PartII.Chapter06.Entry_6_5_1.part02LiteralStatement at hp
    have hleft : (∑' n : ℕ, q ^ n / qPoch (-q) q (2 * n + 1)) =
        ∑' n : ℕ, secondLeftTerm q n := by
      apply tsum_congr
      intro n
      simp only [secondLeftTerm, qPoch_eq_finite]
    have hright1 : (∑' n : ℕ, q ^ (((12 * n) * n) + (5 * n)) * (1 - q ^ ((14 * n) + 7))) =
        ∑' n : ℕ, thirdRightTerm q n := by
      apply tsum_congr
      intro n
      simp only [thirdRightTerm]
      congr 2 <;> ring
    have hright2 : (∑' n : ℕ, q ^ (((12 * n) * n) + (11 * n)) * (1 - q ^ ((2 * n) + 1))) =
        ∑' n : ℕ, fourthRightTerm q n := by
      apply tsum_congr
      intro n
      simp only [fourthRightTerm]
      congr 2 <;> ring
    rw [hleft, hright1, hright2]
    exact hp
  exact ⟨h1, h2, h3, h4⟩
