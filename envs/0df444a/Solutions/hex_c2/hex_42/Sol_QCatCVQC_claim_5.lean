-- Prove2me | solution 1 for QCatCVQC.claim_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:14:00.761318+00:00
-- url     : https://prove2.me/submissions/2f809def-8d1d-4c22-ba10-5872495a8cf1

import Mathlib
import Definitions.hex_8a.hex_8b.Def_QCatCVQC_Amp_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QCatCVQC
open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Claim5Aux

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

lemma prob_nonneg (g : RepGame E) (hg : g.Valid) {N : ℕ} (h : Fin N → HStep E) :
    0 ≤ g.prob h := by
  rw [prob_eq]
  exact Finset.prod_nonneg fun i _ => qk_nonneg g hg _ _

lemma pT_le_one (g : RepGame E) (hg : g.Valid) (τ : List (HStep E)) : g.pT τ ≤ 1 := by
  obtain ⟨hTn, -, -, -⟩ := hg τ
  have h1 := (valid_sums g hg τ).1
  have h0 : 0 ≤ ∑ e, g.kT τ (false, e) := Finset.sum_nonneg fun e _ => hTn _
  unfold RepGame.pT
  linarith

open Classical in
/-- The weight of one round in the abort supermartingale: a failed test kills the weight, a round
with `p_T < 1 - η` multiplies it by `(1 - η/2)⁻¹`. -/
noncomputable def fk (g : RepGame E) (η : ℝ) (τ : List (HStep E)) (st : HStep E) : ℝ :=
  if abortedH τ then 1
  else if st.1 = false ∧ st.2.1 = false then 0
  else if g.pT τ < 1 - η then (1 - η / 2)⁻¹ else 1

lemma fk_nonneg (g : RepGame E) (η : ℝ) (hη : η ≤ 1) (τ : List (HStep E)) (st : HStep E) :
    0 ≤ fk g η τ st := by
  unfold fk
  have : 0 < (1 - η / 2) := by linarith
  split_ifs <;> first | exact (inv_pos.mpr this).le | norm_num

lemma one_step_f (g : RepGame E) (hg : g.Valid) (η : ℝ) (hη : 0 < η ∧ η ≤ 1)
    (τ : List (HStep E)) : ∑ st, qk g τ st * fk g η τ st ≤ 1 := by
  by_cases ha : abortedH τ
  · have : ∀ st, fk g η τ st = 1 := fun st => by unfold fk; rw [if_pos ha]
    simp only [this, mul_one, qk_sum g hg τ, le_refl]
  · obtain ⟨hT, hC⟩ := valid_sums g hg τ
    have hpT := pT_le_one g hg τ
    set F : ℝ := if g.pT τ < 1 - η then (1 - η / 2)⁻¹ else 1 with hF
    have hf : ∀ st : HStep E, fk g η τ st =
        if st.1 = false ∧ st.2.1 = false then 0 else F := fun st => by
      unfold fk; rw [if_neg ha]
    have hq : ∀ st : HStep E, qk g τ st = (1 / 2 : ℝ) *
        (if st.1 then g.kC τ st.2 else g.kT τ st.2) := fun st => by
      unfold qk; rw [if_neg ha]
    rw [sum_step]
    simp only [hf, hq, if_true, Bool.false_eq_true, Bool.true_eq_false, if_false, false_and,
      and_false, and_self, and_true, true_and, mul_zero, add_zero]
    have key : ∀ e, 1 / 2 * g.kC τ (true, e) * F + 1 / 2 * g.kC τ (false, e) * F +
        1 / 2 * g.kT τ (true, e) * F = F / 2 * (g.kC τ (true, e) + g.kC τ (false, e) +
          g.kT τ (true, e)) := fun e => by ring
    rw [Finset.sum_congr rfl fun e _ => key e, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hpT' : g.pT τ = ∑ e, g.kT τ (true, e) := rfl
    rw [← hpT', hC]
    rw [hF]
    split_ifs with hb
    · have h2 : 0 < 1 - η / 2 := by linarith
      rw [div_mul_eq_mul_div, inv_mul_eq_div, div_div, div_le_one (by positivity)]
      linarith
    · linarith

lemma Z_bound (g : RepGame E) (hg : g.Valid) (η : ℝ) (hη : 0 < η ∧ η ≤ 1) (N : ℕ) :
    ∑ h : Fin N → HStep E, g.prob h * ∏ i : Fin N, fk g η (pre h i.val) (h i) ≤ 1 := by
  induction N with
  | zero => simp [prob_eq]
  | succ N ih =>
    rw [sum_snoc]
    calc ∑ h' : Fin N → HStep E, ∑ a : HStep E,
          g.prob (Fin.snoc h' a : Fin (N + 1) → HStep E) *
            ∏ i : Fin (N + 1), fk g η (pre (Fin.snoc h' a : Fin (N + 1) → HStep E) i.val)
              ((Fin.snoc h' a : Fin (N + 1) → HStep E) i)
        = ∑ h' : Fin N → HStep E, g.prob h' * (∏ i : Fin N, fk g η (pre h' i.val) (h' i)) *
            ∑ a : HStep E, qk g (List.ofFn h') a * fk g η (List.ofFn h') a := by
          apply Finset.sum_congr rfl
          intro h' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [prob_snoc, Fin.prod_univ_castSucc]
          have e1 : ∀ i : Fin N, fk g η (pre (Fin.snoc h' a : Fin (N + 1) → HStep E)
              (Fin.castSucc i).val) ((Fin.snoc h' a : Fin (N + 1) → HStep E) (Fin.castSucc i)) =
              fk g η (pre h' i.val) (h' i) := fun i => by
            rw [Fin.val_castSucc, pre_snoc h' a i.val (le_of_lt i.isLt), Fin.snoc_castSucc]
          simp only [e1]
          rw [Fin.val_last, pre_snoc_last, Fin.snoc_last]
          ring
      _ ≤ ∑ h' : Fin N → HStep E, g.prob h' * (∏ i : Fin N, fk g η (pre h' i.val) (h' i)) * 1 := by
          apply Finset.sum_le_sum
          intro h' _
          exact mul_le_mul_of_nonneg_left (one_step_f g hg η hη _)
            (mul_nonneg (prob_nonneg g hg h')
              (Finset.prod_nonneg fun i _ => fk_nonneg g η hη.2 _ _))
      _ ≤ 1 := by simpa using ih

lemma not_aborted_pre {N : ℕ} (h : Fin N → HStep E) (hna : ¬ abortedH (List.ofFn h)) (i : ℕ) :
    ¬ abortedH (pre h i) := by
  rintro ⟨st, hst, h1⟩
  exact hna ⟨st, List.mem_of_mem_take hst, h1⟩

lemma not_fail {N : ℕ} (h : Fin N → HStep E) (hna : ¬ abortedH (List.ofFn h)) (i : Fin N) :
    ¬ ((h i).1 = false ∧ (h i).2.1 = false) := by
  intro hf
  exact hna ⟨h i, List.mem_ofFn.mpr ⟨i, rfl⟩, hf⟩

lemma Z_eq (g : RepGame E) (η : ℝ) {N : ℕ} (h : Fin N → HStep E)
    (hna : ¬ abortedH (List.ofFn h)) :
    ∏ i : Fin N, fk g η (pre h i.val) (h i) =
      (1 - η / 2)⁻¹ ^ (Finset.univ.filter fun i : Fin N => g.pT (pre h i.val) < 1 - η).card := by
  classical
  have : ∀ i : Fin N, fk g η (pre h i.val) (h i) =
      if g.pT (pre h i.val) < 1 - η then (1 - η / 2)⁻¹ else 1 := fun i => by
    unfold fk
    rw [if_neg (not_aborted_pre h hna i.val), if_neg (not_fail h hna i)]
  rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one]

end Claim5Aux

open Claim5Aux in
/-- **Claim 5** (proof of Theorem 14; arXiv:2602.09282v2, p. 52, PDF 55). The unconditioned experiment
of Construction 4 satisfies `Pr[τ_λ is accepted and τ_λ ∉ Good_λ] ≤ e^{−ηΔN/48}`, `Δ = c − s`.

Stated for every sequential test/check experiment: fair branch choices, arbitrary history-dependent
conditional laws of the verdicts (Definition 14 with `K = ⌊ΔN/24⌋`). -/
theorem solution {E : Type} [Fintype E] [Inhabited E] (g : RepGame E) (hg : g.Valid) (N : ℕ) (c s η : ℝ) (hη : 0 < η ∧ η ≤ 1) (hΔ : 0 < c - s) :
    g.P N (fun h => acceptedH c s h ∧ ¬ g.Good c s η h) ≤ Real.exp (-(η * (c - s) * N / 48)) := by
  classical
  set K : ℕ := ⌊(c - s) * N / 24⌋₊ with hK
  set r : ℝ := 1 - η / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r ≤ 1 := by rw [hr]; linarith
  unfold RepGame.P
  calc _ ≤ ∑ h : Fin N → HStep E, r ^ (K + 1) *
          (g.prob h * ∏ i : Fin N, fk g η (pre h i.val) (h i)) := by
        apply Finset.sum_le_sum
        intro h _
        split_ifs with hev
        · obtain ⟨⟨hna, hratio⟩, hng⟩ := hev
          rw [Z_eq g η h hna]
          set B := (Finset.univ.filter fun i : Fin N => g.pT (pre h i.val) < 1 - η).card with hB
          -- the number of bad rounds exceeds `K`
          have hcard : (Finset.univ.filter fun i : Fin N => 1 - η ≤ g.pT (pre h i.val)).card + B
              = N := by
            rw [hB, add_comm, ← Finset.card_union_of_disjoint]
            · rw [Finset.filter_union_right]
              have : (Finset.univ.filter fun i : Fin N =>
                  g.pT (pre h i.val) < 1 - η ∨ 1 - η ≤ g.pT (pre h i.val)) = Finset.univ := by
                apply Finset.filter_true_of_mem
                intro i _
                exact lt_or_ge _ _
              rw [this, Finset.card_univ, Fintype.card_fin]
            · rw [Finset.disjoint_filter]
              intro i _ h1 h2
              linarith
          have hKB : K + 1 ≤ B := by
            have hng' : ¬ ((N : ℝ) - K ≤
                ((Finset.univ.filter fun i : Fin N => 1 - η ≤ g.pT (pre h i.val)).card : ℝ)) :=
              fun hh => hng ⟨⟨hna, hratio⟩, hh⟩
            have h1 := lt_of_not_ge hng'
            have h2 : (((Finset.univ.filter fun i : Fin N => 1 - η ≤ g.pT (pre h i.val)).card : ℕ)
                : ℝ) + (B : ℝ) = (N : ℝ) := by exact_mod_cast hcard
            have h3 : (K : ℝ) < (B : ℝ) := by linarith
            exact Nat.succ_le_of_lt (by exact_mod_cast h3)
          have hpos := prob_nonneg g hg h
          have hpow : 1 ≤ r ^ (K + 1) * r⁻¹ ^ B := by
            rw [inv_pow, ← div_eq_mul_inv, one_le_div (pow_pos hr0 _)]
            exact pow_le_pow_of_le_one hr0.le hr1 hKB
          nlinarith
        · exact mul_nonneg (pow_pos hr0 _).le (mul_nonneg (prob_nonneg g hg h)
            (Finset.prod_nonneg fun i _ => fk_nonneg g η hη.2 _ _))
    _ = r ^ (K + 1) * ∑ h : Fin N → HStep E,
          g.prob h * ∏ i : Fin N, fk g η (pre h i.val) (h i) := by rw [Finset.mul_sum]
    _ ≤ r ^ (K + 1) * 1 := mul_le_mul_of_nonneg_left (Z_bound g hg η hη N) (pow_pos hr0 _).le
    _ ≤ Real.exp (-(η / 2)) ^ (K + 1) := by
        rw [mul_one]
        apply pow_le_pow_left₀ hr0.le
        have := Real.add_one_le_exp (-(η / 2))
        rw [hr]; linarith
    _ = Real.exp (-(η / 2) * (K + 1 : ℕ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(η * (c - s) * N / 48)) := by
        apply Real.exp_le_exp.mpr
        have hfl : (c - s) * N / 24 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
        push_cast
        nlinarith
