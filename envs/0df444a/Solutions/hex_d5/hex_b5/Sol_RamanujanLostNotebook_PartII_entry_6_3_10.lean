-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_6_3_10
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:31:58.17401+00:00
-- url     : https://prove2.me/submissions/35bc14e6-e160-451c-8ea7-447b55bfcd79

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_c7.hex_6f.Def_RNotes_PartII_Chapter06_Entry_6_3_10_Proof
import Definitions.hex_29.hex_13.Def_RNotes_PartII_Chapter06_Entry_6_4_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_6_3_10`

Title: Fourth-power specialization.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.3.10, p. 123.
Follows from: `RNotes.PartII.Chapter06.Entry_6_3_10_Proof.literalStatement`. rnote proves `Entry_6_3_10.literalStatement q` for every complex q with |q|<1 (analytic continuation from real q via the identity theorem, since the printed proof assumes q real). The statement is sum (-q;q^2)_n q^(2n)/(-q^4;q^4)_n = sum (-1)^n q^T(n) + (q psi(q)/(q^8;q^8)_inf) sum (-1)^n q^(12n^2+8n)(1+q^(8n+4)), the same as the node. The two denominator conditions are automatic on the disk
(Entry_6_3_10.literalAdmissible_of_printedDomain), so the node's hden1, hden2 are redundant.
Difference: Definitions: rnote uses Upstream.finiteQPoch (an abbreviation of RNotesQseries.qPoch, the finite product over k < n of (1 - a q^k)) and RNotes.qPochhammerInfinity (tprod of the same factors) where the node uses qPoch and qPochInf; the translation is by unfolding.
Difference: Node's hden1, hden2 are redundant (automatic for |q|<1).
Difference: psi(q): node uses thetaPsi q, rnote its own psi with natural-division exponent n(n+1)/2 (equal).
Difference: The node also concludes Summable and Multipliable conjuncts that are not part of the rnote theorem statement (rnote states only the equality of tsums); the Multipliable facts follow from the convergence lemmas for qPochhammerInfinity on the unit disk, and summability of the literal quotient terms has to be derived from the summability lemmas of the denominator-cleared series (see note).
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
theorem solution (q : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch (-(q ^ 4)) (q ^ 4) k ≠ 0)
    (hden2 : (qPochInf (q ^ 8) (q ^ 8)) ≠ 0) :
    (Summable (fun n : ℕ => (((qPoch (-q) (q ^ 2) n) * (q ^ (2 * n))) / (qPoch (-(q ^ 4)) (q ^ 4) n)))) ∧
    (Summable (fun n : ℕ => (((-1) ^ n) * (q ^ ((n * (n + 1)) / 2))))) ∧
    (Summable (fun k : ℕ => q ^ (k * (k + 1) / 2))) ∧
    (Summable (fun n : ℕ => ((((-1) ^ n) * (q ^ (((12 * n) * n) + (8 * n)))) * (1 + (q ^ ((8 * n) + 4)))))) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 8) * (q ^ 8) ^ k)) ∧
    ((∑' n : ℕ, (((qPoch (-q) (q ^ 2) n) * (q ^ (2 * n))) / (qPoch (-(q ^ 4)) (q ^ 4) n))) = ((∑' n : ℕ, (((-1) ^ n) * (q ^ ((n * (n + 1)) / 2)))) + (((q * (thetaPsi q)) / (qPochInf (q ^ 8) (q ^ 8))) * (∑' n : ℕ, ((((-1) ^ n) * (q ^ (((12 * n) * n) + (8 * n)))) * (1 + (q ^ ((8 * n) + 4)))))))) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq8 : ‖q ^ 8‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h1 : Summable (fun n : ℕ =>
      (qPoch (-q) (q ^ 2) n * q ^ (2 * n)) / qPoch (-(q ^ 4)) (q ^ 4) n) := by
    obtain ⟨C1, hC1⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (-q) (q ^ 2) hq2
    have hinf : RNotes.qPochhammerInfinity (-(q ^ 4)) (q ^ 4) ≠ 0 :=
      RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-(q ^ 4)) (q ^ 4) hq4
        (fun n => by rw [← qPoch_eq_finite]; exact hden1 n)
    obtain ⟨C2, hC2⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-(q ^ 4)) (q ^ 4) hq4 hinf
    have hscore : Summable (fun n : ℕ => C1 * C2 * ‖q‖ ^ (2 * n)) := by
      have hq2' : ‖q‖ ^ 2 < 1 := by
        rw [← norm_pow]
        exact hq2
      have hgeom : Summable (fun n : ℕ => (‖q‖ ^ 2) ^ n) :=
        summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) 2) hq2'
      have h := hgeom.mul_left (C1 * C2)
      apply h.congr
      intro n
      rw [pow_mul]
    apply Summable.of_norm_bounded hscore
    intro n
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_inv]
    have h1' : ‖qPoch (-q) (q ^ 2) n‖ ≤ C1 := by
      rw [qPoch_eq_finite]
      exact hC1 n
    have h2' : ‖qPoch (-(q ^ 4)) (q ^ 4) n‖⁻¹ ≤ C2 := by
      rw [qPoch_eq_finite]
      simpa [norm_inv] using hC2 n
    have hC1nn : 0 ≤ C1 := le_trans (norm_nonneg _) h1'
    calc
      ‖qPoch (-q) (q ^ 2) n‖ * ‖q‖ ^ (2 * n) * ‖qPoch (-(q ^ 4)) (q ^ 4) n‖⁻¹
          ≤ (C1 * ‖q‖ ^ (2 * n)) * C2 := by
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right h1' (pow_nonneg (norm_nonneg q) (2 * n)))
              h2' (inv_nonneg.mpr (norm_nonneg _))
              (mul_nonneg hC1nn (pow_nonneg (norm_nonneg q) (2 * n)))
      _ = C1 * C2 * ‖q‖ ^ (2 * n) := by ring
  have h2 : Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ ((n * (n + 1)) / 2)) := by
    have h := RNotes.PartII.Chapter06.Entry_6_3_9_Proof.thetaTerm_summable 1 q hq
    apply h.congr
    intro n
    simp only [RNotes.PartII.Chapter06.Entry_6_3_9.thetaTerm]
  have h3 : Summable (fun k : ℕ => q ^ (k * (k + 1) / 2)) := by
    have h := RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm_summable 1 q hq
    apply h.congr
    intro k
    simp only [RNotes.PartII.Chapter06.Entry_6_4_1.psiTerm, one_pow, one_mul]
  have h4 : Summable (fun n : ℕ =>
      ((-1 : ℂ) ^ n * q ^ ((12 * n) * n + (8 * n)) * (1 + q ^ ((8 * n) + 4)))) := by
    have hgeom : Summable (fun n : ℕ => 2 * (‖q‖ ^ 8) ^ n) := by
      have hq8' : ‖q‖ ^ 8 < 1 := by
        rw [← norm_pow]
        exact hq8
      exact (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) 8) hq8').mul_left 2
    apply Summable.of_norm_bounded hgeom
    intro n
    have hone : ‖(1 : ℂ) + q ^ ((8 * n) + 4)‖ ≤ 2 := by
      calc ‖(1 : ℂ) + q ^ ((8 * n) + 4)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ ((8 * n) + 4)‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by
            rw [norm_one, norm_pow]
            have : ‖q‖ ^ ((8 * n) + 4) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
            linarith
        _ = 2 := by norm_num
    have hqexp : ‖q‖ ^ ((12 * n) * n + (8 * n)) ≤ (‖q‖ ^ 8) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith [sq_nonneg n])
    calc ‖(-1 : ℂ) ^ n * q ^ ((12 * n) * n + (8 * n)) * (1 + q ^ ((8 * n) + 4))‖
        = ‖(-1 : ℂ) ^ n‖ * ‖q ^ ((12 * n) * n + (8 * n))‖ *
            ‖(1 : ℂ) + q ^ ((8 * n) + 4)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ 1 * (‖q‖ ^ 8) ^ n * 2 := by
          rw [show ‖(-1 : ℂ) ^ n‖ = 1 from by rw [norm_pow]; norm_num, norm_pow]
          gcongr
      _ = 2 * (‖q‖ ^ 8) ^ n := by ring
  have h5 : Multipliable (fun k : ℕ => 1 - (q ^ 8) * (q ^ 8) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 8) (q ^ 8))
    exact (RNotes.qPochhammer_converges (q ^ 8) (q ^ 8) hq8).multipliable
  have h6 : (∑' n : ℕ, ((qPoch (-q) (q ^ 2) n * q ^ (2 * n)) /
        qPoch (-(q ^ 4)) (q ^ 4) n)) =
      (∑' n : ℕ, ((-1 : ℂ) ^ n * q ^ ((n * (n + 1)) / 2))) +
        ((q * thetaPsi q) / qPochInf (q ^ 8) (q ^ 8)) *
          (∑' n : ℕ, ((-1 : ℂ) ^ n * q ^ ((12 * n) * n + (8 * n)) *
            (1 + q ^ ((8 * n) + 4)))) := by
    have hp := RNotes.PartII.Chapter06.Entry_6_3_10_Proof.literalStatement q hq
    unfold RNotes.PartII.Chapter06.Entry_6_3_10.literalStatement at hp
    have hleft : (∑' n : ℕ, ((qPoch (-q) (q ^ 2) n * q ^ (2 * n)) /
        qPoch (-(q ^ 4)) (q ^ 4) n)) =
        RNotes.PartII.Chapter06.Entry_6_3_10.leftSeries q := by
      unfold RNotes.PartII.Chapter06.Entry_6_3_10.leftSeries
      apply tsum_congr
      intro n
      change qPoch (-q) (q ^ 2) n * q ^ (2 * n) / qPoch (-(q ^ 4)) (q ^ 4) n =
        Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ (2 * n) /
          Upstream.finiteQPoch (-(q ^ 4)) (q ^ 4) n
      simp only [qPoch_eq_finite]
    have htheta : (∑' n : ℕ, ((-1 : ℂ) ^ n * q ^ ((n * (n + 1)) / 2))) =
        RNotes.PartII.Chapter06.Entry_6_3_10.partialThetaSeries q := by
      unfold RNotes.PartII.Chapter06.Entry_6_3_10.partialThetaSeries
      apply tsum_congr
      intro n
      change (-1 : ℂ) ^ n * q ^ ((n * (n + 1)) / 2) =
        RNotes.PartII.Chapter06.Entry_6_3_10.partialThetaTerm q n
      rfl
    have hpsi : thetaPsi q = RNotes.PartII.Chapter06.Entry_6_3_10.psi q := by
      unfold thetaPsi RNotes.PartII.Chapter06.Entry_6_3_10.psi
      apply tsum_congr
      intro n
      rfl
    have hcorr : (∑' n : ℕ, ((-1 : ℂ) ^ n * q ^ ((12 * n) * n + (8 * n)) *
        (1 + q ^ ((8 * n) + 4)))) =
        RNotes.PartII.Chapter06.Entry_6_3_10.correctionSeries q := by
      unfold RNotes.PartII.Chapter06.Entry_6_3_10.correctionSeries
      apply tsum_congr
      intro n
      change (-1 : ℂ) ^ n * q ^ ((12 * n) * n + (8 * n)) * (1 + q ^ ((8 * n) + 4)) =
        RNotes.PartII.Chapter06.Entry_6_3_10.correctionTerm q n
      simp only [RNotes.PartII.Chapter06.Entry_6_3_10.correctionTerm, pow_two]
      ring_nf
    rw [hleft, htheta, hpsi, hcorr]
    rw [hp]
    rw [qPochInf_eq]
  exact ⟨h1, h2, h3, h4, h5, h6⟩
