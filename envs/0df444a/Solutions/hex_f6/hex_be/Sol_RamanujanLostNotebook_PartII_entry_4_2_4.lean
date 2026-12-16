-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_2_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:28:50.915324+00:00
-- url     : https://prove2.me/submissions/c1814886-5a1a-4d77-9308-8abf8459e467

import Definitions.hex_e1.hex_fb.Def_RamanujanLostNotebook_PartII_ch04_ch04ScaledPoch
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_fb.hex_3a.Def_RNotes_PartII_Chapter04_Entry_4_2_4
import Definitions.hex_9f.hex_6e.Def_RNotes_P2M_PartII_entry_4_2_4_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_2_4`

Title: Two-parameter Watson specialization.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.4, p. 84.
Follows from: only in part, from `RNotes.PartII.Chapter04.Entry_4_2_4.identity`. rnote proves prefactor * leftSeries = rightSeries (prefactor (-aq;q)_inf/(-bq;q)_inf, right summands with a 1/(-bq;q)_n denominator) for ‖q‖<1, all a, and b with all (-bq;q)_n nonzero, by specializing Entry 4.2.3 (a -> -a, c = 0). Numerator homogeneousPoch a b q n = prod_{k<n}(b - a q^(k+1)) equals the node's ch04ScaledPoch b (a*q) q n. The node removes the b-hypothesis by multiplying
through by (-bq;q)_inf and using (-b q^(n+1);q)_inf; for admissible b the node follows from rnote's identity by product splitting, but non-admissible b is not covered (rnote also records that the printed domain does not exclude those b: `printedDomain_failures`).
Difference: rnote requires DenominatorAdmissible b q; the node has no hypothesis on b.
Difference: rnote's right term has 1/(-bq;q)_n and prefactor 1/(-bq;q)_inf; the node uses qPochInf(-b q^(n+1)) q and prefactor qPochInf(-aq) q alone.
Difference: Node states Summable and HasSum; rnote states tsum equality, with separate summability from Entry 4.2.3 (leftTerm_eq_entry423 etc.).
Difference: Exponent 2n^2+n and n(n+1)/2 are polynomial/triangular forms in rnote.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      ch04ScaledPoch b (a * q) q n * q ^ (n * (n + 1) / 2) / qPoch q q n) ∧
    HasSum (fun n : ℕ =>
      ch04ScaledPoch b (a * q) q n * qPoch (-a * q) q n * (1 + a * q ^ (2 * n + 1)) * a ^ n * q ^ (2 * n ^ 2 + n) * qPochInf (-b * q ^ (n + 1)) q / qPoch q q n)
      ((qPochInf (-a * q) q) * (∑' n : ℕ,
        ch04ScaledPoch b (a * q) q n * q ^ (n * (n + 1) / 2) / qPoch q q n)) := by
  by_cases hq0 : q = 0
  · subst q
    have hLfun : (fun n : ℕ =>
        ch04ScaledPoch b (a * 0) 0 n * 0 ^ (n * (n + 1) / 2) / qPoch 0 0 n)
        = fun n : ℕ => if n = 0 then (1 : ℂ) else 0 := by
      funext n
      by_cases hn : n = 0
      · subst n; simp [ch04ScaledPoch, qPoch]
      · have hexp : n * (n + 1) / 2 ≠ 0 := by
          have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
          have h2 : 2 ≤ n * (n + 1) := by nlinarith
          exact ne_of_gt (Nat.div_pos h2 (by norm_num))
        simp [ch04ScaledPoch, qPoch, hn, hexp]
    have hRfun : (fun n : ℕ =>
        ch04ScaledPoch b (a * 0) 0 n * qPoch (-a * 0) 0 n *
          (1 + a * 0 ^ (2 * n + 1)) * a ^ n * 0 ^ (2 * n ^ 2 + n) *
          qPochInf (-b * 0 ^ (n + 1)) 0 / qPoch 0 0 n)
        = fun n : ℕ => if n = 0 then (1 : ℂ) else 0 := by
      funext n
      by_cases hn : n = 0
      · subst n; simp [ch04ScaledPoch, qPoch, qPochInf]
      · simp [ch04ScaledPoch, qPoch, qPochInf, hn]
    rw [hLfun, hRfun]
    constructor
    · exact summable_of_ne_finset_zero (s := {0}) (by intro n hn; simp at hn; simp [hn])
    · have h := hasSum_ite_eq (0 : ℕ) (1 : ℂ)
      convert h using 1
      simp [qPochInf]
  · -- q ≠ 0
    have hqPoch_prod : ∀ (x y : ℂ) (m : ℕ),
        RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
      intro x y m
      induction m with
      | zero => simp [RNotesQseries.qPoch_zero]
      | succ m ih =>
          rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]
    have hqPoch_eq : ∀ (x y : ℂ) (m : ℕ),
        qPoch x y m = RNotes.Upstream.finiteQPoch x y m := by
      intro x y m
      change qPoch x y m = RNotesQseries.qPoch x y m
      rw [hqPoch_prod]
      rfl
    have hqPochInf_eq : ∀ (x y : ℂ),
        qPochInf x y = RNotes.qPochhammerInfinity x y := by
      intro x y
      simp [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
    have hL : Summable (fun n : ℕ =>
        ch04ScaledPoch b (a * q) q n * q ^ (n * (n + 1) / 2) / qPoch q q n) := by
      have hEuler : qPochInf q q ≠ 0 := by
        rw [hqPochInf_eq]
        exact RNotes.eulerPochhammerInfinity_ne_zero q hq
      obtain ⟨Cq, hCq⟩ :=
        RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hEuler
      have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hCq 0)
      let K : ℝ := ‖b‖ + ‖a‖
      have hK0 : 0 ≤ K := by positivity
      let z : ℂ := (K : ℂ) * q
      have hmajor : Summable (fun n : ℕ => Cq * ‖RNotes.thetaNatTerm z q n‖) :=
        (RNotes.summable_thetaNatTerm z q hq).norm.mul_left Cq
      apply hmajor.of_norm_bounded
      intro n
      have hH : ‖ch04ScaledPoch b (a * q) q n‖ ≤ K ^ n := by
        have h := RNotes.PartII.Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
          b (-(a * q)) q hq n
        have hch : ch04ScaledPoch b (a * q) q n =
            RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch b (-(a * q)) q n := by
          unfold ch04ScaledPoch RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
          apply Finset.prod_congr rfl
          intro k hk
          ring
        rw [hch]
        calc
          ‖RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch b (-(a * q)) q n‖
              ≤ (‖b‖ + ‖-(a * q)‖) ^ n := h
          _ ≤ (‖b‖ + ‖a‖) ^ n := by
            apply pow_le_pow_left₀ (by positivity)
            rw [norm_neg, norm_mul]
            linarith [mul_le_of_le_one_right (norm_nonneg a) hq.le]
          _ = K ^ n := rfl
      have htheta : K ^ n * ‖q ^ (n * (n + 1) / 2)‖ = ‖RNotes.thetaNatTerm z q n‖ := by
        dsimp [z]
        simp only [RNotes.thetaNatTerm, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hK0,
          RNotes.forward_triangular_eq_choose_add, pow_add]
        rw [mul_pow]
        ring
      have hqinv : ‖(qPoch q q n)⁻¹‖ ≤ Cq := by
        rw [hqPoch_eq]
        exact hCq n
      have h1 : ‖ch04ScaledPoch b (a * q) q n‖ * ‖q ^ (n * (n + 1) / 2)‖ ≤
          K ^ n * ‖q ^ (n * (n + 1) / 2)‖ :=
        mul_le_mul_of_nonneg_right hH (norm_nonneg _)
      have h2 : ‖ch04ScaledPoch b (a * q) q n‖ * ‖q ^ (n * (n + 1) / 2)‖ *
            ‖(qPoch q q n)⁻¹‖ ≤ K ^ n * ‖q ^ (n * (n + 1) / 2)‖ * Cq :=
        mul_le_mul h1 hqinv (norm_nonneg _)
          (mul_nonneg (pow_nonneg hK0 n) (norm_nonneg _))
      calc
        ‖ch04ScaledPoch b (a * q) q n * q ^ (n * (n + 1) / 2) / qPoch q q n‖
            = ‖ch04ScaledPoch b (a * q) q n‖ * ‖q ^ (n * (n + 1) / 2)‖ *
                ‖(qPoch q q n)⁻¹‖ := by
              simp only [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
        _ ≤ K ^ n * ‖q ^ (n * (n + 1) / 2)‖ * Cq := h2
        _ = Cq * ‖RNotes.thetaNatTerm z q n‖ := by
              rw [htheta]; ring
    have hR : Summable (fun n : ℕ =>
        ch04ScaledPoch b (a * q) q n * qPoch (-a * q) q n *
          (1 + a * q ^ (2 * n + 1)) * a ^ n * q ^ (2 * n ^ 2 + n) *
          qPochInf (-b * q ^ (n + 1)) q / qPoch q q n) := by
      have hEuler : qPochInf q q ≠ 0 := by
        rw [hqPochInf_eq]
        exact RNotes.eulerPochhammerInfinity_ne_zero q hq
      obtain ⟨CQ, hCQ⟩ :=
        RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hEuler
      have hCQ0 : 0 ≤ CQ := (norm_nonneg _).trans (hCQ 0)
      obtain ⟨CP, hCP⟩ :=
        RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-a * q) q hq
      have hCP0 : 0 ≤ CP := (norm_nonneg _).trans (hCP 0)
      have hqInfCont : Continuous (fun x : ℂ => RNotes.qPochhammerInfinity (x * q) q) :=
        RNotes.PartII.Chapter04.Entry_4_2_1.continuous_aqPochhammerInfinity q hq
      obtain ⟨CQinf0, hCQinf0⟩ :=
        (isCompact_closedBall (0 : ℂ) ‖b‖).exists_bound_of_continuousOn hqInfCont.continuousOn
      let CQinf : ℝ := max 0 CQinf0
      have hCQinf0' : 0 ≤ CQinf := le_max_left _ _
      have hQinf : ∀ n : ℕ, ‖qPochInf (-b * q ^ (n + 1)) q‖ ≤ CQinf := by
        intro n
        have hx : ‖-b * q ^ n‖ ≤ ‖b‖ := by
          rw [norm_mul, norm_neg, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg b) (pow_le_one₀ (norm_nonneg q) hq.le)
        have hmem : -b * q ^ n ∈ Metric.closedBall (0 : ℂ) ‖b‖ := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hx
        have h := hCQinf0 (-b * q ^ n) hmem
        have harg : (-b * q ^ n) * q = -b * q ^ (n + 1) := by
          rw [pow_succ]; ring
        rw [hqPochInf_eq, ← harg]
        exact h.trans (le_max_right _ _)
      let K : ℝ := (‖b‖ + ‖a‖) * ‖a‖
      have hK0 : 0 ≤ K := by positivity
      let D : ℝ := CP * (1 + ‖a‖) * CQinf * CQ
      have hD0 : 0 ≤ D := by positivity
      have hmajor : Summable (fun n : ℕ => D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
        (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
      apply hmajor.of_norm_bounded
      intro n
      have hH : ‖ch04ScaledPoch b (a * q) q n‖ ≤ (‖b‖ + ‖a‖) ^ n := by
        have h := RNotes.PartII.Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
          b (-(a * q)) q hq n
        have hch : ch04ScaledPoch b (a * q) q n =
            RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch b (-(a * q)) q n := by
          unfold ch04ScaledPoch RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
          apply Finset.prod_congr rfl
          intro k hk
          ring
        rw [hch]
        calc
          ‖RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch b (-(a * q)) q n‖
              ≤ (‖b‖ + ‖-(a * q)‖) ^ n := h
          _ ≤ (‖b‖ + ‖a‖) ^ n := by
            apply pow_le_pow_left₀ (by positivity)
            rw [norm_neg, norm_mul]
            linarith [mul_le_of_le_one_right (norm_nonneg a) hq.le]
      have hP : ‖qPoch (-a * q) q n‖ ≤ CP := by
        rw [hqPoch_eq]; exact hCP n
      have hlin : ‖1 + a * q ^ (2 * n + 1)‖ ≤ 1 + ‖a‖ := by
        calc
          ‖1 + a * q ^ (2 * n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖a * q ^ (2 * n + 1)‖ := norm_add_le _ _
          _ = 1 + ‖a‖ * ‖q‖ ^ (2 * n + 1) := by rw [norm_mul, norm_pow]; norm_num
          _ ≤ 1 + ‖a‖ := by
            have hqpow : ‖q‖ ^ (2 * n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
            nlinarith [mul_le_of_le_one_right (norm_nonneg a) hqpow]
      have hQinv : ‖qPoch q q n‖⁻¹ ≤ CQ := by
        rw [← norm_inv, hqPoch_eq]; exact hCQ n
      have hqpow : ‖q‖ ^ (2 * n ^ 2 + n) ≤ ‖q‖ ^ (n ^ 2) := by
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
      have hQinf_n := hQinf n
      simp only [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
      calc
        ‖ch04ScaledPoch b (a * q) q n‖ * ‖qPoch (-a * q) q n‖ *
            ‖1 + a * q ^ (2 * n + 1)‖ * ‖a‖ ^ n * ‖q‖ ^ (2 * n ^ 2 + n) *
            ‖qPochInf (-b * q ^ (n + 1)) q‖ * ‖qPoch q q n‖⁻¹
            ≤ (‖b‖ + ‖a‖) ^ n * CP * (1 + ‖a‖) * ‖a‖ ^ n *
                ‖q‖ ^ (n ^ 2) * CQinf * CQ := by
              gcongr
        _ = D * (K ^ n * ‖q‖ ^ (n ^ 2)) := by
              dsimp [D, K]
              rw [mul_pow]
              ring
    have hch_hom : ∀ (b' : ℂ) (n : ℕ), ch04ScaledPoch b' (a * q) q n =
        RNotes.PartII.Chapter04.Entry_4_2_4.homogeneousPoch a b' q n := by
      intro b' n
      simp only [RNotes.PartII.Chapter04.Entry_4_2_4.homogeneousPoch,
        RNotes.PartII.Chapter04.Entry_4_2_4.Entry423.homogeneousPoch,
        RNotes.PartII.Chapter04.Entry_4_2_3.homogeneousPoch,
        RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch, ch04ScaledPoch]
      apply Finset.prod_congr rfl
      intro k hk
      ring
    have hident : ∀ b : ℂ,
        RNotes.PartII.Chapter04.Entry_4_2_3.DenominatorAdmissible b q →
        qPochInf (-a * q) q * (∑' n : ℕ,
          ch04ScaledPoch b (a * q) q n * q ^ (n * (n + 1) / 2) / qPoch q q n) =
        ∑' n : ℕ,
          ch04ScaledPoch b (a * q) q n * qPoch (-a * q) q n *
            (1 + a * q ^ (2 * n + 1)) * a ^ n * q ^ (2 * n ^ 2 + n) *
            qPochInf (-b * q ^ (n + 1)) q / qPoch q q n := by
      intro b' hb
      have hq2 : ‖q ^ 2‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      have hL_eq : (∑' n : ℕ,
          ch04ScaledPoch b' (a * q) q n * q ^ (n * (n + 1) / 2) / qPoch q q n) =
          RNotes.PartII.Chapter04.Entry_4_2_4.leftSeries a b' q := by
        unfold RNotes.PartII.Chapter04.Entry_4_2_4.leftSeries
        apply tsum_congr
        intro n
        rw [hqPoch_eq]
        unfold RNotes.PartII.Chapter04.Entry_4_2_4.leftTerm
        rw [hch_hom b' n]
        rfl
      have hR_eq : (∑' n : ℕ,
          ch04ScaledPoch b' (a * q) q n * qPoch (-a * q) q n *
            (1 + a * q ^ (2 * n + 1)) * a ^ n * q ^ (2 * n ^ 2 + n) *
            qPochInf (-b' * q ^ (n + 1)) q / qPoch q q n) =
          qPochInf (-b' * q) q *
            RNotes.PartII.Chapter04.Entry_4_2_4.rightSeries a b' q := by
        unfold RNotes.PartII.Chapter04.Entry_4_2_4.rightSeries
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n
        rw [hqPochInf_eq]
        simp only [hqPoch_eq]
        unfold RNotes.PartII.Chapter04.Entry_4_2_4.rightTerm
        rw [hch_hom b' n]
        rw [hqPochInf_eq]
        simp only [RNotes.PartII.Chapter04.Entry_4_2_4.sourceExponent]
        rw [show -(a * q) = -a * q by ring]
        have hsplit := RNotes.qPochhammerInfinity_eq_finite_mul_shift (-b' * q) q hq n
        have hshift : (-b' * q) * q ^ n = -b' * q ^ (n + 1) := by
          rw [pow_succ]; ring
        rw [hshift] at hsplit
        rw [hsplit]
        have hQb : RNotes.Upstream.finiteQPoch (-b' * q) q n ≠ 0 := hb n
        have hQb' : RNotes.Upstream.finiteQPoch (-(q * b')) q n ≠ 0 := by
          rw [show -(q * b') = -b' * q by ring]
          exact hQb
        field_simp [hQb']
      rw [hL_eq, hR_eq]
      have hB : qPochInf (-b' * q) q ≠ 0 := by
        rw [hqPochInf_eq]
        exact RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-b' * q) q hq hb
      have h := RNotes.PartII.Chapter04.Entry_4_2_4.identity a b' q hq hb
      unfold RNotes.PartII.Chapter04.Entry_4_2_4.statement at h
      have hpref : RNotes.PartII.Chapter04.Entry_4_2_4.prefactor a b' q =
          qPochInf (-a * q) q / qPochInf (-b' * q) q := by
        unfold RNotes.PartII.Chapter04.Entry_4_2_4.prefactor
        rw [hqPochInf_eq, hqPochInf_eq]
        rw [show -(a * q) = -a * q by ring]
      rw [hpref] at h
      have hB' : qPochInf (-(q * b')) q ≠ 0 := by
        rw [show -(q * b') = -b' * q by ring]
        exact hB
      have hmul := congrArg (fun x => x * qPochInf (-(q * b')) q) h
      field_simp [hB'] at hmul
      rw [show -(a * q) = -a * q by ring, show -(q * b') = -b' * q by ring] at hmul
      exact hmul
    have hcontL : Continuous (fun b : ℂ => ∑' n : ℕ,
        ch04ScaledPoch b (a * q) q n * q ^ (n * (n + 1) / 2) / qPoch q q n) :=
      continuous_leftSeries_in_b a q hq
    have hcontR : Continuous (fun b : ℂ => ∑' n : ℕ,
        ch04ScaledPoch b (a * q) q n * qPoch (-a * q) q n *
          (1 + a * q ^ (2 * n + 1)) * a ^ n * q ^ (2 * n ^ 2 + n) *
          qPochInf (-b * q ^ (n + 1)) q / qPoch q q n) :=
      continuous_rightSeries_in_b a q hq
    have hdense : Dense {b : ℂ |
        RNotes.PartII.Chapter04.Entry_4_2_3.DenominatorAdmissible b q} := by
      have hcount : ({b : ℂ |
          ¬ RNotes.PartII.Chapter04.Entry_4_2_3.DenominatorAdmissible b q}).Countable := by
        have hsub : {b : ℂ |
            ¬ RNotes.PartII.Chapter04.Entry_4_2_3.DenominatorAdmissible b q} ⊆
            Set.range (fun k : ℕ => -(q ^ (k + 1))⁻¹) := by
          intro b hb
          simp only [Set.mem_setOf_eq,
            RNotes.PartII.Chapter04.Entry_4_2_3.DenominatorAdmissible,
            RNotes.PartII.Chapter01.Entry_1_3_2.DenominatorAdmissible] at hb
          push_neg at hb
          obtain ⟨n, hn⟩ := hb
          change RNotesQseries.qPoch (-b * q) q n = 0 at hn
          rw [hqPoch_prod] at hn
          obtain ⟨k, hk, hz⟩ := Finset.prod_eq_zero_iff.mp hn
          refine Set.mem_range.mpr ⟨k, ?_⟩
          have hqk : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
          have h1 : (-b) * q * q ^ k = 1 := by
            have hz' : 1 = (-b * q) * q ^ k := sub_eq_zero.mp hz
            rw [← hz']
          have h2 : -b * q ^ (k + 1) = 1 := by
            rw [pow_succ]
            calc
              -b * (q ^ k * q) = (-b) * q * q ^ k := by ring
              _ = 1 := h1
          have h3 : b * q ^ (k + 1) = -1 := by linear_combination -h2
          rw [eq_comm]
          field_simp [hqk]
          exact h3
        exact (Set.countable_range _).mono hsub
      have h := hcount.dense_compl ℂ
      convert h using 1
      ext b
      simp
    refine ⟨hL, ?_⟩
    have hd := hdense.denseRange_val
    have heq : (fun b : ℂ => qPochInf (-a * q) q *
        (∑' n : ℕ, ch04ScaledPoch b (a * q) q n * q ^ (n * (n + 1) / 2) / qPoch q q n)) =
        (fun b : ℂ => ∑' n : ℕ,
          ch04ScaledPoch b (a * q) q n * qPoch (-a * q) q n *
            (1 + a * q ^ (2 * n + 1)) * a ^ n * q ^ (2 * n ^ 2 + n) *
            qPochInf (-b * q ^ (n + 1)) q / qPoch q q n) := by
      apply hd.equalizer (continuous_const.mul hcontL) hcontR
      funext b
      exact hident b b.property
    have hval := congrFun heq b
    rw [hval]
    exact hR.hasSum
