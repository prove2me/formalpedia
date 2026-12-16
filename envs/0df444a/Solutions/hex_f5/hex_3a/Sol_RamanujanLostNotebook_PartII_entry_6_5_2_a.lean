-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_6_5_2_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:33:53.190641+00:00
-- url     : https://prove2.me/submissions/9dbcdc11-c871-4ed8-8f97-fc9b4da3217c

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_9b.hex_bc.Def_RNotes_PartII_Chapter06_Entry_6_5_2_Quintuple
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_6_5_2_a`

Title: Even-length bilateral quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.5.2, p. 137, eq. (6.5.7).
Follows from: `RNotes.PartII.Chapter06.Entry_6_5_2.part01`. rnote proves all four linked formulas (6.5.7) to (6.5.10) of Entry 6.5.2 for every |q|<1 as the conjunction `Entry_6_5_2.entry` (module Entry_6_5_2_Quintuple); the individual parts are the theorems named here. Every denominator is shown nonzero on the disk (Entry_6_5_2.literalAdmissible_of_printedDomain), so the node's hden hypotheses are automatic. Node (6.5.7): sum q^n/(q;q)_(2n) = (sum_Z q^(12n^2+n) - q
sum_Z q^(12n^2+7n))/phi(-q). Theorem is `part01` (statement `part01LiteralStatement`); a q = 0 case is handled separately inside.
Difference: rnote writes the denominator as phiNeg q := ramanujanTheta (-q) (-q) (Foundation theta, same definition as the platform ramanujanTheta), whereas the node writes thetaPhi (-q) = sum over Z of (-q)^(natAbs k^2); the two agree termwise since k(k+1)/2 + k(k-1)/2 = k^2 (a short reindexing lemma, not found in Chapter06). rnote writes 1/phiNeg * (A - q B) while the node writes (A - q B)/thetaPhi(-q). rnote's bilateral exponents are integer powers q^(12 n^2 + n)
(zpow) while the node writes (..).toNat; the exponents 12n^2+n, 12n^2+7n, 12n^2+5n, 12n^2+11n are nonnegative for all integers n, so they agree.
Difference: Definitions: rnote uses Upstream.finiteQPoch (an abbreviation of RNotesQseries.qPoch, the finite product over k < n of (1 - a q^k)) and RNotes.qPochhammerInfinity (tprod of the same factors) where the node uses qPoch and qPochInf; the translation is by unfolding.
Difference: Node's Summable conjuncts (the three bilateral sums and the theta series) are not stated in rnote's theorem; quadraticLane_summable in Entry_6_5_2_Quintuple covers the bilateral lanes.
-/
namespace RamanujanLostNotebook.PartII

open RNotes
open RNotes.PartII.Chapter06.Entry_6_5_2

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

private lemma firstLeftTerm_summable'' (q : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch q q k ≠ 0) :
    Summable (fun n : ℕ => q ^ n / qPoch q q (2 * n)) := by
  have hinf : RNotes.qPochhammerInfinity q q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch q q hq
      (fun n => by rw [← qPoch_eq_finite]; exact hden1 n)
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hinf
  have hscore : Summable (fun n : ℕ => ‖q‖ ^ n * C) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right C
  apply Summable.of_norm_bounded hscore
  intro n
  rw [div_eq_mul_inv, norm_mul, norm_pow]
  have hC' : ‖(qPoch q q (2 * n))⁻¹‖ ≤ C := by
    rw [qPoch_eq_finite]
    simpa [norm_inv] using hC (2 * n)
  exact mul_le_mul rfl.le hC' (norm_nonneg _) (by positivity)

private lemma two_mul_thetaForwardInteger (n : ℤ) :
    2 * RNotes.thetaForwardInteger n = n * (n + 1) := by
  unfold RNotes.thetaForwardInteger
  rw [mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)

private lemma two_mul_thetaBackwardInteger (n : ℤ) :
    2 * RNotes.thetaBackwardInteger n = n * (n - 1) := by
  unfold RNotes.thetaBackwardInteger
  rw [mul_comm]
  have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
    convert Int.two_dvd_mul_add_one (n - 1) using 1
    ring
  exact Int.ediv_mul_cancel hdiv

private lemma theta_exponent_sum (n : ℤ) :
    (RNotes.thetaForwardExponent n : ℤ) + RNotes.thetaBackwardExponent n = n ^ 2 := by
  rw [RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast]
  nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]

private lemma natAbs_sq_cast (n : ℤ) : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
  simpa only [pow_two] using (Int.natAbs_mul_self (a := n))

private lemma thetaPhi_neg_eq_phiNeg (q : ℂ) :
    thetaPhi (-q) = phiNeg q := by
  unfold thetaPhi phiNeg RNotes.ramanujanTheta RNotes.ramanujanThetaTerm
  apply tsum_congr
  intro n
  rw [← pow_add]
  congr 1
  exact_mod_cast (natAbs_sq_cast n).trans (theta_exponent_sum n).symm

private lemma twelve_sq_add_mul_nonneg (n : ℤ) (c : ℤ) (hc0 : 0 ≤ c) (hc11 : c ≤ 11) :
    0 ≤ 12 * n ^ 2 + c * n := by
  have h : 12 * n ^ 2 + c * n = n * (12 * n + c) := by ring
  rw [h]
  by_cases hn : 0 ≤ n
  · exact mul_nonneg hn (by nlinarith)
  · have hn' : n ≤ -1 := by omega
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by nlinarith)

private lemma zpow_eq_pow_toNat_one (q : ℂ) (n : ℤ) :
    q ^ (12 * n ^ 2 + n) = q ^ ((12 * n * n + n).toNat) := by
  conv_rhs => rw [show (12 * n * n + n : ℤ) = 12 * n ^ 2 + 1 * n by ring]
  rw [← zpow_natCast,
    Int.toNat_of_nonneg (twelve_sq_add_mul_nonneg n 1 (by norm_num) (by norm_num))]
  congr 1
  ring

private lemma zpow_eq_pow_toNat_seven (q : ℂ) (n : ℤ) :
    q ^ (12 * n ^ 2 + 7 * n) = q ^ ((12 * n * n + 7 * n).toNat) := by
  conv_rhs => rw [show (12 * n * n + 7 * n : ℤ) = 12 * n ^ 2 + 7 * n by ring]
  rw [← zpow_natCast,
    Int.toNat_of_nonneg (twelve_sq_add_mul_nonneg n 7 (by norm_num) (by norm_num))]

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
open RNotes
open RNotes.PartII.Chapter06.Entry_6_5_2
theorem solution (q : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch q q k ≠ 0)
    (hden2 : (thetaPhi (-q)) ≠ 0) :
    (Summable (fun n : ℕ => ((q ^ n) / (qPoch q q (2 * n))))) ∧
    (Summable (fun n : ℤ => (q ^ ((((12 * n) * n) + n)).toNat))) ∧
    (Summable (fun n : ℤ => (q ^ ((((12 * n) * n) + (7 * n))).toNat))) ∧
    (Summable (fun k : ℤ => (-q) ^ (k.natAbs ^ 2))) ∧
    ((∑' n : ℕ, ((q ^ n) / (qPoch q q (2 * n)))) = (((∑' n : ℤ, (q ^ ((((12 * n) * n) + n)).toNat)) - (q * (∑' n : ℤ, (q ^ ((((12 * n) * n) + (7 * n))).toNat)))) / (thetaPhi (-q)))) := by
  have h1 : Summable (fun n : ℕ => q ^ n / qPoch q q (2 * n)) :=
    firstLeftTerm_summable'' q hq hden1
  have h2 : Summable (fun n : ℤ => q ^ ((((12 * n) * n) + n)).toNat) := by
    have h := quadraticLane_summable q hq 1 (by norm_num) (by norm_num)
    apply h.congr
    intro n
    have h' : (12 * n ^ 2 + 1 * n : ℤ) = 12 * n ^ 2 + n := by ring
    rw [h']
    exact zpow_eq_pow_toNat_one q n
  have h3 : Summable (fun n : ℤ => q ^ ((((12 * n) * n) + (7 * n))).toNat) := by
    have h := quadraticLane_summable q hq 7 (by norm_num) (by norm_num)
    apply h.congr
    intro n
    exact zpow_eq_pow_toNat_seven q n
  have h4 : Summable (fun k : ℤ => (-q) ^ (k.natAbs ^ 2)) := by
    have hab : ‖(-q) * (-q)‖ < 1 := by
      rw [← pow_two, norm_pow, norm_neg]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have h := RNotes.thetaSummable_of_norm_mul_lt_one (-q) (-q) hab
    unfold RNotes.ThetaSummable at h
    apply h.congr
    intro n
    rw [RNotes.ramanujanThetaTerm]
    rw [← pow_add]
    congr 1
    exact_mod_cast (theta_exponent_sum n).trans (natAbs_sq_cast n).symm
  have h5 : (∑' n : ℕ, q ^ n / qPoch q q (2 * n)) =
      ((∑' n : ℤ, q ^ ((((12 * n) * n) + n)).toNat) -
        q * (∑' n : ℤ, q ^ ((((12 * n) * n) + (7 * n))).toNat)) / thetaPhi (-q) := by
    have hp := part01 q hq
    unfold part01LiteralStatement at hp
    have hleft : (∑' n : ℕ, q ^ n / qPoch q q (2 * n)) =
        ∑' n : ℕ, firstLeftTerm q n := by
      apply tsum_congr
      intro n
      simp only [firstLeftTerm, qPoch_eq_finite]
    have hright1 : (∑' n : ℤ, q ^ ((((12 * n) * n) + n)).toNat) =
        ∑' n : ℤ, firstThetaTerm q n := by
      apply tsum_congr
      intro n
      simp only [firstThetaTerm]
      exact (zpow_eq_pow_toNat_one q n).symm
    have hright2 : (∑' n : ℤ, q ^ ((((12 * n) * n) + (7 * n))).toNat) =
        ∑' n : ℤ, secondThetaTerm q n := by
      apply tsum_congr
      intro n
      simp only [secondThetaTerm]
      exact (zpow_eq_pow_toNat_seven q n).symm
    rw [hleft, hright1, hright2, thetaPhi_neg_eq_phiNeg]
    rw [hp]
    rw [div_eq_mul_inv]
    ring
  exact ⟨h1, h2, h3, h4, h5⟩
