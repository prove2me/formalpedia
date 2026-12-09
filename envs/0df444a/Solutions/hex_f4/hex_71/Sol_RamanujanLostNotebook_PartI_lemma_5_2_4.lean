-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_5_2_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T22:43:13.54898+00:00
-- url     : https://prove2.me/submissions/7a3c476a-277f-49be-97de-02338fa3b1eb

import Definitions.hex_48.hex_c9.Def_RamanujanLostNotebook_PartI_ch05_ch05Continuants
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch05_ch05P
import Definitions.hex_d4.hex_91.Def_RamanujanLostNotebook_PartI_ch05_ch05Q
import Definitions.hex_ec.hex_d2.Def_RamanujanLostNotebook_PartI_ch05_ch05R
import Definitions.hex_d1.hex_21.Def_RNotes_PartI_Chapter05_Entry_5_2_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_5_2_4`

Title: Analyticity of the small-parameter periodic fraction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Lemma 5.2.4, p. 130, Lemma 5.2.4.
Follows from: only in part, from `RNotes.PartI.Chapter05.Entry_5_2_1.entry_5_2_1`. rnote proves convergence of the approximants P_n/Q_n of R(a)=a/(1+aq/(1+...)) for q a primitive mth root and |a|<1/4 (entry_5_2_1; also `StrictCF.PQ_tendsto` and `StrictCF.Q_ne_zero` give convergence and nonvanishing of Q_n under ‖b k‖ ≤ r < 1/4). Complex differentiability of the limit on the disk is not in rnote. Confidence medium (ch05R is not vendored, so the identification of
ch05R with the limit is assumed).
Difference: rnote has no DifferentiableOn conjunct: analyticity of a ↦ R(a) on |a|<1/4 is not proved.
Difference: rnote `Entry_5_2_1.entry_5_2_1` gives Tendsto of P/Q to an explicit value (P_{m-1} + (1/2)(-1+sqrt(1+4a^m)))/Q_{m-1}; the node asks Tendsto to `ch05R a q` (definition not vendored in p2m/Definitions).
Difference: Nonvanishing of Q_N for all N is in rnote as `StrictCF.Q_ne_zero` (for b = numer a q and r = ‖a‖, needing the bound ‖b k‖ ≤ ‖a‖ for k ≥ 1, proved privately inside entry_5_2_1 using ‖q‖=1); it is not stated for the exact node hypotheses.
Difference: rnote P/Q are `cfP/cfQ` with denominators 1 and numerators `numer a q n = a*q^(n-1)`; platform `ch05P 0 (fun k => a*q^(k-1)) (fun _ => 1)` is the same recurrence (unchecked in Lean).
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter05.ContinuedFractionDefs
open RNotes.PartI.Chapter05.StrictCF
open RNotes.PartI.Chapter05.Entry_5_2_1

private lemma numer_eq (a q : ℂ) : numer a q = fun k => a * q ^ (k - 1) := rfl

private lemma ch05P_eq_P (a : ℕ → ℂ) (n : ℕ) :
    ch05P 0 a (fun _ => 1) n = P a n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n hn hn1 =>
    change (fun _ => (1 : ℂ)) (n + 2) * ch05P 0 a (fun _ => 1) (n + 1) +
        a (n + 2) * ch05P 0 a (fun _ => 1) n =
      (fun _ => (1 : ℂ)) (n + 2) * P a (n + 1) + a (n + 2) * P a n
    rw [hn, hn1]

private lemma ch05Q_eq_Q (a : ℕ → ℂ) (n : ℕ) :
    ch05Q 0 a (fun _ => 1) n = Q a n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n hn hn1 =>
    change (fun _ => (1 : ℂ)) (n + 2) * ch05Q 0 a (fun _ => 1) (n + 1) +
        a (n + 2) * ch05Q 0 a (fun _ => 1) n =
      (fun _ => (1 : ℂ)) (n + 2) * Q a (n + 1) + a (n + 2) * Q a n
    rw [hn, hn1]

private lemma ch05R_eq_limit (a q : ℂ) :
    ch05R a q = limit (numer a q) 1 := by
  unfold ch05R limit tail
  congr 1
  funext n
  rw [bp_eq_PQ]
  simp only [ch05P_eq_P, ch05Q_eq_Q, numer_eq]

private lemma P_numer_differentiable (q : ℂ) (n : ℕ) :
    Differentiable ℂ (fun a : ℂ => P (fun k => a * q ^ (k - 1)) n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one =>
    simp only [P, cfP_one]
    exact differentiable_id.mul (differentiable_const _)
  | more n hn hn1 =>
    have h : (fun a : ℂ => P (fun k => a * q ^ (k - 1)) (n + 2)) =
        (fun a : ℂ => P (fun k => a * q ^ (k - 1)) (n + 1) +
          a * q ^ (n + 1) * P (fun k => a * q ^ (k - 1)) n) := by
      funext a
      simp only [P, cfP_succ_succ]
      rw [show n + 2 - 1 = n + 1 by omega]
      ring
    rw [h]
    exact hn1.add ((differentiable_id.mul (differentiable_const _)).mul hn)

private lemma Q_numer_differentiable (q : ℂ) (n : ℕ) :
    Differentiable ℂ (fun a : ℂ => Q (fun k => a * q ^ (k - 1)) n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Q]
  | one =>
    simp only [Q, cfQ_one]
    exact differentiable_const _
  | more n hn hn1 =>
    have h : (fun a : ℂ => Q (fun k => a * q ^ (k - 1)) (n + 2)) =
        (fun a : ℂ => Q (fun k => a * q ^ (k - 1)) (n + 1) +
          a * q ^ (n + 1) * Q (fun k => a * q ^ (k - 1)) n) := by
      funext a
      simp only [Q, cfQ_succ_succ]
      rw [show n + 2 - 1 = n + 1 by omega]
      ring
    rw [h]
    exact hn1.add ((differentiable_id.mul (differentiable_const _)).mul hn)

private lemma one_add_four_pow_mem_slitPlane (m : ℕ) (hm : 0 < m) {a : ℂ}
    (ha : ‖a‖ < (1 / 4 : ℝ)) : 1 + 4 * a ^ m ∈ Complex.slitPlane := by
  rw [Complex.slitPlane, Set.mem_ofPred_eq]
  left
  have hnorm : ‖a ^ m‖ < 1 / 4 := by
    rw [norm_pow]
    calc
      ‖a‖ ^ m < (1 / 4 : ℝ) ^ m := pow_lt_pow_left₀ ha (norm_nonneg a) (ne_of_gt hm)
      _ ≤ (1 / 4 : ℝ) ^ 1 := by
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have hre : -‖a ^ m‖ ≤ (a ^ m).re := neg_le_of_abs_le (Complex.abs_re_le_norm _)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  norm_num
  linarith

private lemma sqrt_term_differentiable (m : ℕ) (hm : 0 < m) :
    DifferentiableOn ℂ (fun a : ℂ => Complex.sqrt (1 + 4 * a ^ m))
      {a : ℂ | ‖a‖ < (1 / 4 : ℝ)} := by
  intro a ha
  apply DifferentiableAt.differentiableWithinAt
  have hinner : DifferentiableAt ℂ (fun a : ℂ => 1 + 4 * a ^ m) a := by
    fun_prop
  have hslit : 1 + 4 * a ^ m ∈ Complex.slitPlane :=
    one_add_four_pow_mem_slitPlane m hm ha
  exact (Complex.differentiableAt_sqrt hslit).comp a hinner

private lemma explicit_differentiable (m : ℕ) (hm : 0 < m) (q : ℂ)
    (hq : IsPrimitiveRoot q m) :
    DifferentiableOn ℂ
      (fun a : ℂ => (P (fun k => a * q ^ (k - 1)) (m - 1) +
        (1 / 2) * (-1 + Complex.sqrt (1 + 4 * a ^ m))) /
        Q (fun k => a * q ^ (k - 1)) (m - 1))
      {a : ℂ | ‖a‖ < (1 / 4 : ℝ)} := by
  intro a ha
  apply DifferentiableAt.differentiableWithinAt
  have hqnorm : ‖q‖ = 1 := by
    have hpow : ‖q‖ ^ m = 1 := by
      calc
        ‖q‖ ^ m = ‖q ^ m‖ := by rw [norm_pow]
        _ = 1 := by rw [hq.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.ne_of_gt hm)).mp hpow
  have hP : DifferentiableAt ℂ (fun a : ℂ => P (fun k => a * q ^ (k - 1)) (m - 1)) a :=
    (P_numer_differentiable q (m - 1)).differentiableAt
  have hQ : DifferentiableAt ℂ (fun a : ℂ => Q (fun k => a * q ^ (k - 1)) (m - 1)) a :=
    (Q_numer_differentiable q (m - 1)).differentiableAt
  have hs : DifferentiableAt ℂ (fun a : ℂ => Complex.sqrt (1 + 4 * a ^ m)) a :=
    (sqrt_term_differentiable m hm).differentiableAt
      ((isOpen_lt continuous_norm continuous_const).mem_nhds ha)
  have hnum : DifferentiableAt ℂ
      (fun a : ℂ => P (fun k => a * q ^ (k - 1)) (m - 1) +
        (1 / 2) * (-1 + Complex.sqrt (1 + 4 * a ^ m))) a :=
    hP.add ((differentiableAt_const (1 / 2 : ℂ)).mul
      ((differentiableAt_const (-1 : ℂ)).add hs))
  exact hnum.div hQ (by
    intro hQ0
    have hb : ∀ k : ℕ, 1 ≤ k → ‖numer a q k‖ ≤ ‖a‖ := by
      intro k hk
      simp [numer, norm_mul, norm_pow, hqnorm]
    have := Q_ne_zero (numer a q) ‖a‖ ha hb (m - 1)
    exact this hQ0)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ContinuedFractionDefs
open RNotes.PartI.Chapter05.StrictCF
open RNotes.PartI.Chapter05.Entry_5_2_1
theorem solution (m : ℕ) (hm : 0 < m) (q : ℂ) (hq : IsPrimitiveRoot q m) :
    DifferentiableOn ℂ (fun a : ℂ => ch05R a q) {a : ℂ | ‖a‖ < (1 / 4 : ℝ)} ∧
    ∀ a : ℂ, ‖a‖ < (1 / 4 : ℝ) →
      (∀ N : ℕ, ch05Q 0 (fun k => a * q ^ (k - 1)) (fun _ => 1) N ≠ 0) ∧
      Tendsto (fun N : ℕ => ch05P 0 (fun k => a * q ^ (k - 1)) (fun _ => 1) N /
        ch05Q 0 (fun k => a * q ^ (k - 1)) (fun _ => 1) N) atTop (𝓝 (ch05R a q)) := by
  have hqnorm : ‖q‖ = 1 := by
    have hpow : ‖q‖ ^ m = 1 := by
      calc
        ‖q‖ ^ m = ‖q ^ m‖ := by rw [norm_pow]
        _ = 1 := by rw [hq.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.ne_of_gt hm)).mp hpow
  have hb : ∀ a : ℂ, ‖a‖ < (1 / 4 : ℝ) → ∀ k : ℕ, 1 ≤ k → ‖numer a q k‖ ≤ ‖a‖ := by
    intro a _ k hk
    simp [numer, norm_mul, norm_pow, hqnorm]
  constructor
  · apply DifferentiableOn.congr (explicit_differentiable m hm q hq)
    intro a ha
    rw [ch05R_eq_limit, limit_eval m q a hq hm ha]
    simp only [Complex.sqrt, one_div, numer_eq]
  · intro a ha
    constructor
    · intro N
      rw [ch05Q_eq_Q]
      exact Q_ne_zero (numer a q) ‖a‖ ha (hb a ha) N
    · have ht := PQ_tendsto (numer a q) ‖a‖ (norm_nonneg a) ha (hb a ha)
      rw [ch05R_eq_limit a q]
      simpa only [ch05P_eq_P, ch05Q_eq_Q, numer_eq] using ht
