-- Prove2me | solution 1 for QCatCVQC.claim_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:09:52.687626+00:00
-- url     : https://prove2.me/submissions/f0ae4f42-08e7-4ce1-bc32-dbacbdb5654d

import Mathlib
import Definitions.hex_8a.hex_8b.Def_QCatCVQC_Amp_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QCatCVQC
open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Claim6Aux

variable {E : Type} [Fintype E] [Inhabited E]

open Classical in
/-- The one-round kernel: the fair branch coin times the conditional law of the outcome. -/
noncomputable def qk (g : RepGame E) (τ : List (HStep E)) (st : HStep E) : ℝ :=
  (1 / 2 : ℝ) *
    if abortedH τ then (if st.2.1 = false ∧ st.2.2 = default then 1 else 0)
    else if st.1 then g.kC τ st.2 else g.kT τ st.2

lemma prob_eq (g : RepGame E) {N : ℕ} (h : Fin N → HStep E) :
    g.prob h = ∏ i : Fin N, qk g (pre h i.val) (h i) := rfl

open Classical in
/-- The martingale increment `X_i - E[X_i | τ_{i-1}]` as a function of the history and the round. -/
noncomputable def dk (g : RepGame E) (τ : List (HStep E)) (st : HStep E) : ℝ :=
  (if st.1 = true ∧ st.2.1 = true ∧ ¬ abortedH τ then 1 else 0) -
    (if abortedH τ then 0 else g.pC τ / 2)

lemma D_eq (g : RepGame E) {N : ℕ} (h : Fin N → HStep E) :
    ∑ i, Xi h i - ∑ i, g.condX h i = ∑ i : Fin N, dk g (pre h i.val) (h i) := by
  rw [← Finset.sum_sub_distrib]
  rfl

lemma sum_step (f : HStep E → ℝ) :
    ∑ st, f st = ∑ e, (f (true, true, e) + f (true, false, e) + f (false, true, e) +
      f (false, false, e)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  ring

lemma valid_sums (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) :
    ∑ e, g.kT τ (true, e) + ∑ e, g.kT τ (false, e) = 1 ∧
    ∑ e, g.kC τ (true, e) + ∑ e, g.kC τ (false, e) = 1 := by
  obtain ⟨-, -, hT, hC⟩ := hg τ
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at hT hC
  exact ⟨hT, hC⟩

lemma pC_bounds (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) :
    0 ≤ g.pC τ ∧ g.pC τ ≤ 1 := by
  obtain ⟨-, hCn, -, -⟩ := hg τ
  have h1 := (valid_sums g hg τ).2
  have h0 : 0 ≤ ∑ e, g.kC τ (false, e) := Finset.sum_nonneg fun e _ => hCn _
  have h2 : 0 ≤ ∑ e, g.kC τ (true, e) := Finset.sum_nonneg fun e _ => hCn _
  unfold RepGame.pC
  constructor <;> linarith

lemma qk_nonneg (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) (st : HStep E) :
    0 ≤ qk g τ st := by
  obtain ⟨hTn, hCn, -, -⟩ := hg τ
  unfold qk
  apply mul_nonneg (by norm_num)
  split_ifs
  · norm_num
  · norm_num
  · exact hCn _
  · exact hTn _

lemma qk_sum (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) : ∑ st, qk g τ st = 1 := by
  obtain ⟨hT, hC⟩ := valid_sums g hg τ
  rw [sum_step]
  unfold qk
  by_cases ha : abortedH τ
  · simp only [ha, if_true]
    rw [Finset.sum_eq_single (default : E)]
    · split_ifs <;> simp_all <;> norm_num
    · intro x _ hx
      split_ifs <;> simp_all
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [ha, if_false]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    linarith

lemma qk_mean (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) :
    ∑ st, qk g τ st * dk g τ st = 0 := by
  obtain ⟨hT, hC⟩ := valid_sums g hg τ
  rw [sum_step]
  unfold qk dk
  by_cases ha : abortedH τ
  · simp [ha]
  · simp only [ha, if_false, not_false_eq_true, and_true, true_and, if_true,
      Bool.false_eq_true, false_and, and_false]
    have key : ∀ e, (1 / 2 : ℝ) * g.kC τ (true, e) * (1 - g.pC τ / 2) +
        (1 / 2 : ℝ) * g.kC τ (false, e) * (0 - g.pC τ / 2) +
        (1 / 2 : ℝ) * g.kT τ (true, e) * (0 - g.pC τ / 2) +
        (1 / 2 : ℝ) * g.kT τ (false, e) * (0 - g.pC τ / 2) =
        (1 / 2 : ℝ) * g.kC τ (true, e) - g.pC τ / 4 *
          (g.kC τ (true, e) + g.kC τ (false, e) + g.kT τ (true, e) + g.kT τ (false, e)) := by
      intro e; ring
    rw [Finset.sum_congr rfl fun e _ => key e, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib]
    have hp : g.pC τ = ∑ e, g.kC τ (true, e) := rfl
    rw [← hp]
    have hsum : g.pC τ + ∑ x, g.kC τ (false, x) + ∑ x, g.kT τ (true, x) + ∑ x, g.kT τ (false, x) = 2 := by
      rw [hp]; linarith
    rw [hsum]; ring

lemma dk_bounds (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) (st : HStep E) :
    -1 ≤ dk g τ st ∧ dk g τ st ≤ 1 := by
  obtain ⟨h0, h1⟩ := pC_bounds g hg τ
  unfold dk
  split_ifs <;> constructor <;> linarith

lemma exp_le_chord (s d : ℝ) (hd1 : -1 ≤ d) (hd2 : d ≤ 1) :
    Real.exp (s * d) ≤ Real.cosh s + d * Real.sinh s := by
  have h := convexOn_exp.2 (Set.mem_univ s) (Set.mem_univ (-s))
    (show (0 : ℝ) ≤ (1 + d) / 2 by linarith) (show (0 : ℝ) ≤ (1 - d) / 2 by linarith)
    (by ring)
  simp only [smul_eq_mul] at h
  have e1 : (1 + d) / 2 * s + (1 - d) / 2 * -s = s * d := by ring
  rw [e1] at h
  rw [Real.cosh_eq, Real.sinh_eq]
  linarith

lemma one_step (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) (s : ℝ) :
    ∑ st, qk g τ st * Real.exp (s * dk g τ st) ≤ Real.exp (s ^ 2 / 2) := by
  calc ∑ st, qk g τ st * Real.exp (s * dk g τ st)
      ≤ ∑ st, qk g τ st * (Real.cosh s + dk g τ st * Real.sinh s) := by
        apply Finset.sum_le_sum
        intro st _
        obtain ⟨h1, h2⟩ := dk_bounds g hg τ st
        exact mul_le_mul_of_nonneg_left (exp_le_chord s _ h1 h2) (qk_nonneg g hg τ st)
    _ = Real.cosh s * ∑ st, qk g τ st + Real.sinh s * ∑ st, qk g τ st * dk g τ st := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro st _
        ring
    _ = Real.cosh s := by rw [qk_sum g hg, qk_mean g hg]; ring
    _ ≤ Real.exp (s ^ 2 / 2) := Real.cosh_le_exp_half_sq s

lemma sum_snoc {N : ℕ} (f : (Fin (N + 1) → HStep E) → ℝ) :
    ∑ h, f h = ∑ h' : Fin N → HStep E, ∑ a : HStep E, f (Fin.snoc h' a) := by
  rw [← (Fin.snocEquiv (fun _ => HStep E)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma ofFn_snoc {N : ℕ} (h' : Fin N → HStep E) (a : HStep E) :
    List.ofFn (Fin.snoc h' a : Fin (N + 1) → HStep E) = List.ofFn h' ++ [a] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma pre_snoc {N : ℕ} (h' : Fin N → HStep E) (a : HStep E) (j : ℕ) (hj : j ≤ N) :
    pre (Fin.snoc h' a : Fin (N + 1) → HStep E) j = pre h' j := by
  unfold pre
  rw [ofFn_snoc, List.take_append_of_le_length (by simpa using hj)]

lemma pre_snoc_last {N : ℕ} (h' : Fin N → HStep E) (a : HStep E) :
    pre (Fin.snoc h' a : Fin (N + 1) → HStep E) N = List.ofFn h' := by
  rw [pre_snoc h' a N le_rfl]
  unfold pre
  rw [List.take_of_length_le (by simp)]

lemma prob_snoc (g : RepGame E) {N : ℕ} (h' : Fin N → HStep E) (a : HStep E) :
    g.prob (Fin.snoc h' a : Fin (N + 1) → HStep E) = g.prob h' * qk g (List.ofFn h') a := by
  rw [prob_eq, prob_eq, Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [Fin.val_castSucc, pre_snoc h' a i.val (le_of_lt i.isLt), Fin.snoc_castSucc]
  · rw [Fin.val_last, pre_snoc_last, Fin.snoc_last]

lemma S_snoc (g : RepGame E) {N : ℕ} (h' : Fin N → HStep E) (a : HStep E) :
    ∑ i : Fin (N + 1), dk g (pre (Fin.snoc h' a : Fin (N + 1) → HStep E) i.val)
      ((Fin.snoc h' a : Fin (N + 1) → HStep E) i) =
      ∑ i : Fin N, dk g (pre h' i.val) (h' i) + dk g (List.ofFn h') a := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.val_castSucc, pre_snoc h' a i.val (le_of_lt i.isLt), Fin.snoc_castSucc]
  · rw [Fin.val_last, pre_snoc_last, Fin.snoc_last]

lemma prob_nonneg (g : RepGame E) (hg : g.Valid) {N : ℕ} (h : Fin N → HStep E) :
    0 ≤ g.prob h := by
  rw [prob_eq]
  exact Finset.prod_nonneg fun i _ => qk_nonneg g hg _ _

lemma mgf_bound (g : RepGame E) (hg : g.Valid) (s : ℝ) (N : ℕ) :
    ∑ h : Fin N → HStep E, g.prob h * Real.exp (s * ∑ i : Fin N, dk g (pre h i.val) (h i)) ≤
      Real.exp (N * (s ^ 2 / 2)) := by
  induction N with
  | zero => simp [prob_eq]
  | succ N ih =>
    rw [sum_snoc]
    calc ∑ h' : Fin N → HStep E, ∑ a : HStep E,
          g.prob (Fin.snoc h' a : Fin (N + 1) → HStep E) *
            Real.exp (s * ∑ i : Fin (N + 1), dk g (pre (Fin.snoc h' a : Fin (N + 1) → HStep E) i.val)
              ((Fin.snoc h' a : Fin (N + 1) → HStep E) i))
        = ∑ h' : Fin N → HStep E, g.prob h' *
            Real.exp (s * ∑ i : Fin N, dk g (pre h' i.val) (h' i)) *
            ∑ a : HStep E, qk g (List.ofFn h') a * Real.exp (s * dk g (List.ofFn h') a) := by
          apply Finset.sum_congr rfl
          intro h' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [prob_snoc, S_snoc, mul_add, Real.exp_add]
          ring
      _ ≤ ∑ h' : Fin N → HStep E, g.prob h' *
            Real.exp (s * ∑ i : Fin N, dk g (pre h' i.val) (h' i)) * Real.exp (s ^ 2 / 2) := by
          apply Finset.sum_le_sum
          intro h' _
          exact mul_le_mul_of_nonneg_left (one_step g hg _ s)
            (mul_nonneg (prob_nonneg g hg h') (Real.exp_pos _).le)
      _ = (∑ h' : Fin N → HStep E, g.prob h' *
            Real.exp (s * ∑ i : Fin N, dk g (pre h' i.val) (h' i))) * Real.exp (s ^ 2 / 2) := by
          rw [Finset.sum_mul]
      _ ≤ Real.exp (N * (s ^ 2 / 2)) * Real.exp (s ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp (((N + 1 : ℕ) : ℝ) * (s ^ 2 / 2)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

end Claim6Aux

open Claim6Aux in
/-- **Claim 6** (proof of Theorem 14; arXiv:2602.09282v2, p. 52, PDF 55). Let `X_i = 1` iff the verifier
picked `V_C` in repetition `i` and the prover passed it (and `X_i = 0` after an abort). Then for every
`γ ∈ (0, 1)`, `Pr[Σ_i X_i − Σ_i E[X_i | τ_{i−1}] ≥ γN] ≤ exp(−γ²N/2)` (8). -/
theorem solution {E : Type} [Fintype E] [Inhabited E] (g : RepGame E) (hg : g.Valid) (N : ℕ) (γ : ℝ) (hγ : 0 < γ ∧ γ < 1) :
    g.P N (fun h => γ * N ≤ ∑ i, Xi h i - ∑ i, g.condX h i) ≤ Real.exp (-(γ ^ 2 * N / 2)) := by
  classical
  unfold RepGame.P
  calc (∑ h : Fin N → HStep E,
        if γ * N ≤ ∑ i, Xi h i - ∑ i, g.condX h i then g.prob h else 0)
      ≤ ∑ h : Fin N → HStep E, g.prob h *
          Real.exp (γ * (∑ i : Fin N, dk g (pre h i.val) (h i) - γ * N)) := by
        apply Finset.sum_le_sum
        intro h _
        rw [D_eq]
        split_ifs with hev
        · have h1 : 1 ≤ Real.exp (γ * (∑ i : Fin N, dk g (pre h i.val) (h i) - γ * N)) :=
            Real.one_le_exp (mul_nonneg hγ.1.le (by linarith))
          nlinarith [prob_nonneg g hg h]
        · exact mul_nonneg (prob_nonneg g hg h) (Real.exp_pos _).le
    _ = Real.exp (-(γ * (γ * N))) * ∑ h : Fin N → HStep E, g.prob h *
          Real.exp (γ * ∑ i : Fin N, dk g (pre h i.val) (h i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        rw [mul_sub, sub_eq_add_neg, Real.exp_add]
        ring
    _ ≤ Real.exp (-(γ * (γ * N))) * Real.exp (N * (γ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (mgf_bound g hg γ N) (Real.exp_pos _).le
    _ = Real.exp (-(γ ^ 2 * N / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
