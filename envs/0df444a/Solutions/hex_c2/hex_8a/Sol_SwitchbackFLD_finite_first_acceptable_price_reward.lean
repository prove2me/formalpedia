-- Prove2me | solution 1 for SwitchbackFLD.finite_first_acceptable_price_reward
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:43:21.043107+00:00
-- url     : https://prove2.me/submissions/fe42ebcd-10bf-4c1c-8af6-24569092137d

import Mathlib
open Finset

private def hitPay {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (s : ℕ) (A : Finset α)
    (w : α → ℝ) (j : Fin n → α) : ℝ :=
  ∑ t : Fin n, if s ≤ t.val ∧ j t ∈ A ∧ ∀ k : Fin n, s ≤ k.val → k<t → j k ∉ A then w (j t) else 0

private theorem tail_skip {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (s : ℕ) (A : Finset α)
    (w : α → ℝ) (j : Fin (n+1) → α) : hitPay (s+1) A w j = hitPay s A w (Fin.tail j) := by
  unfold hitPay;rw [Fin.sum_univ_succ];simp only [Fin.val_zero,show ¬s+1≤0 by omega,false_and,if_false,zero_add]
  apply sum_congr rfl;intro t _
  have h : (∀ k : Fin (n+1), s+1 ≤ k.val → k<t.succ → j k∉A) ↔ ∀ k : Fin n, s≤k.val → k<t → Fin.tail j k∉A := by
    rw [Fin.forall_fin_succ];simp [Fin.tail,Fin.succ_lt_succ_iff]
  have iff : (s+1 ≤ t.succ.val ∧ j t.succ ∈ A ∧ ∀ k : Fin (n+1), s+1 ≤ k.val → k<t.succ → j k∉A) ↔
      (s ≤ t.val ∧ Fin.tail j t ∈ A ∧ ∀ k : Fin n, s ≤ k.val → k<t → Fin.tail j k∉A) :=
    and_congr Nat.succ_le_succ_iff (and_congr Iff.rfl h)
  split_ifs with h1 h2 h3
  · rfl
  · exact (h2 (iff.mp h1)).elim
  · exact (h1 (iff.mpr h3)).elim
  · rfl

private theorem tail_start {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α)
    (w : α → ℝ) (j : Fin (n+1) → α) :
    hitPay 0 A w j = if j 0 ∈ A then w (j 0) else hitPay 0 A w (Fin.tail j) := by
  unfold hitPay;rw [Fin.sum_univ_succ]
  by_cases hj : j 0 ∈ A
  · simp [hj,Fin.forall_fin_succ]
  · simp [hj,Fin.forall_fin_succ,Fin.tail]

private theorem prodPaths {n : ℕ} {α : Type*} [Fintype α] (q : α → ℝ) (hs : ∑ i,q i=1) :
    (∑ j : Fin n → α, ∏ t,q (j t)) = 1 := by
  simpa [hs] using (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset α)) (fun _ i => q i)).symm

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (q : α → ℝ) (hs : ∑ i,q i=1)
    (w : α → ℝ) (A : Finset α) (T s : ℕ) :
    (∑ j : Fin T → α, (∏ k,q (j k)) *
      ∑ t : Fin T, (if s ≤ t.val ∧ j t ∈ A ∧ ∀ k : Fin T, s ≤ k.val → k<t → j k∉A then w (j t) else 0)) =
      (∑ i ∈ A,q i*w i) * ∑ h ∈ range (T-s), (∑ i ∈ univ \ A,q i)^h := by
  classical
  change (∑ j : Fin T → α, (∏ k,q (j k)) * hitPay s A w j) = _
  induction T generalizing s with
  | zero => simp [hitPay]
  | succ n ih =>
    let B := ∑ i ∈ A,q i*w i
    let r := ∑ i ∈ univ \ A,q i
    let X (s : ℕ) := ∑ j : Fin n → α, (∏ t,q (j t)) * hitPay s A w j
    have ih' (s) : X s = B * ∑ h ∈ range (n-s), r^h := ih s
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp]
    rw [Fintype.sum_prod_type]
    have tail (i : α) (j : Fin n → α) : Fin.tail (Fin.consEquiv (fun _ : Fin (n+1) => α) (i,j)) = j := rfl
    cases s with
    | succ s =>
      simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,tail_skip,tail,Fin.tail_cons,mul_assoc,← Finset.mul_sum,← Finset.sum_mul,hs,one_mul,Nat.succ_sub_succ_eq_sub]
      exact ih s
    | zero =>
      simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,tail_start,tail,Fin.tail_cons,Nat.sub_zero]
      have row (i : α) : (∑ j : Fin n → α, q i*(∏ t,q (j t)) *
          (if i ∈ A then w i else hitPay 0 A w j)) = if i∈A then q i*w i else q i*X 0 := by
        by_cases hi : i∈A
        · simp only [if_pos hi, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, prodPaths q hs,one_mul]
        · simp only [if_neg hi,mul_assoc,← Finset.mul_sum,X]
      simp_rw [row]
      rw [Finset.sum_ite]
      have h1 : univ.filter (· ∈ A) = A := by ext; simp
      have h2 : univ.filter (· ∉ A) = univ \ A := by ext; simp
      rw [h1,h2,← Finset.sum_mul]
      change B+r*X 0 = B * ∑ h ∈ range (n+1),r^h
      rw [ih',Nat.sub_zero,Finset.sum_range_succ']
      simp only [pow_succ',← Finset.mul_sum,pow_zero];ring
