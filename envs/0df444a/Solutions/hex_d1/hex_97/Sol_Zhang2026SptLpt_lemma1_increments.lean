-- Prove2me | solution 1 for Zhang2026SptLpt.lemma1_increments
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T15:32:04.979469+00:00
-- url     : https://prove2.me/submissions/b407b181-3c2a-47b8-8baa-803a78ceb04a

import Mathlib
import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs

set_option autoImplicit false

open Finset

namespace Zhang2026SptLpt.L1

/-- A machine minimising the next position coefficient `(v i + 1) / s i`. -/
noncomputable def argminIdx {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (v : Fin m → ℕ) : Fin m :=
  Classical.choose (exists_min_image univ (fun i => ((v i : ℝ) + 1) / s i) ⟨⟨0, hm⟩, mem_univ _⟩)

theorem argminIdx_spec {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (v : Fin m → ℕ) (i : Fin m) :
    ((v (argminIdx s hm v) : ℝ) + 1) / s (argminIdx s hm v) ≤ ((v i : ℝ) + 1) / s i :=
  (Classical.choose_spec (exists_min_image univ (fun i => ((v i : ℝ) + 1) / s i)
    ⟨⟨0, hm⟩, mem_univ _⟩)).2 i (mem_univ _)

/-- Greedy job counts: add one job to a machine with the smallest next coefficient. -/
noncomputable def greedy {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) : ℕ → Fin m → ℕ
  | 0 => fun _ => 0
  | t + 1 => fun i => greedy s hm t i + if i = argminIdx s hm (greedy s hm t) then 1 else 0

/-- The machine chosen at greedy step `t`. -/
noncomputable def gch {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (t : ℕ) : Fin m :=
  argminIdx s hm (greedy s hm t)

theorem greedy_succ {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (t : ℕ) (i : Fin m) :
    greedy s hm (t + 1) i = greedy s hm t i + if i = gch s hm t then 1 else 0 := rfl

theorem greedy_eq_count {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (t : ℕ) (i : Fin m) :
    greedy s hm t i = ∑ u ∈ range t, if gch s hm u = i then 1 else 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [greedy_succ, sum_range_succ, ih]
    congr 1
    by_cases h : i = gch s hm t
    · simp [h]
    · simp [h, Ne.symm h]

theorem greedy_sum {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (t : ℕ) :
    ∑ i, greedy s hm t i = t := by
  induction t with
  | zero => simp [greedy]
  | succ t ih =>
    simp only [greedy_succ, sum_add_distrib, ih, sum_ite_eq', mem_univ, if_true]

theorem greedy_inv {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i) (t : ℕ)
    (i i' : Fin m) : (greedy s hm t i : ℝ) / s i ≤ ((greedy s hm t i' : ℝ) + 1) / s i' := by
  induction t generalizing i i' with
  | zero =>
    simp only [greedy, Nat.cast_zero, zero_div, zero_add]
    exact (div_pos one_pos (hs i')).le
  | succ t ih =>
    have hmono : ((greedy s hm t i' : ℝ) + 1) / s i' ≤ ((greedy s hm (t + 1) i' : ℝ) + 1) / s i' := by
      apply div_le_div_of_nonneg_right _ (hs i').le
      rw [greedy_succ]; push_cast; split_ifs <;> linarith
    rw [greedy_succ]
    by_cases h : i = gch s hm t
    · subst h
      simp only [if_true, Nat.cast_add, Nat.cast_one]
      exact (argminIdx_spec s hm _ i').trans hmono
    · simp only [h, if_false, add_zero]
      exact (ih i i').trans hmono

/-- One machine: `a(a+1)/(2s) + (b - a) θ ≤ b(b+1)/(2s)` when `a/s ≤ θ ≤ (a+1)/s`. -/
theorem one_machine (a b : ℕ) (s θ : ℝ) (hs : 0 < s) (h1 : (a : ℝ) / s ≤ θ)
    (h2 : θ ≤ ((a : ℝ) + 1) / s) :
    (a : ℝ) * (a + 1) / (2 * s) + ((b : ℝ) - a) * θ ≤ (b : ℝ) * (b + 1) / (2 * s) := by
  set u := θ * s with hu
  have hθ : θ = u / s := by rw [hu, mul_div_assoc, div_self hs.ne', mul_one]
  rw [hθ] at h1 h2 ⊢
  have hu1 : (a : ℝ) ≤ u := (div_le_div_iff_of_pos_right hs).mp h1
  have hu2 : u ≤ (a : ℝ) + 1 := (div_le_div_iff_of_pos_right hs).mp h2
  have key : (a : ℝ) * (a + 1) / 2 + ((b : ℝ) - a) * u ≤ (b : ℝ) * (b + 1) / 2 := by
    have hz1 : (0 : ℝ) ≤ ((b : ℝ) - a) * ((b : ℝ) - a - 1) := by
      have : (0 : ℤ) ≤ ((b : ℤ) - a) * ((b : ℤ) - a - 1) := by
        rcases le_or_gt (b : ℤ) a with h | h <;> nlinarith
      exact_mod_cast this
    have hz2 : (0 : ℝ) ≤ ((b : ℝ) - a) * ((b : ℝ) - a + 1) := by
      have : (0 : ℤ) ≤ ((b : ℤ) - a) * ((b : ℤ) - a + 1) := by
        rcases le_or_gt (b : ℤ) a with h | h
        · rcases eq_or_lt_of_le h with h' | h'
          · rw [h']; simp
          · nlinarith
        · nlinarith
      exact_mod_cast this
    rcases le_total (a : ℝ) b with hab | hab
    · nlinarith [mul_le_mul_of_nonneg_left hu2 (sub_nonneg.mpr hab)]
    · nlinarith [mul_le_mul_of_nonneg_left hu1 (sub_nonneg.mpr hab)]
  have e1 : (a : ℝ) * (a + 1) / (2 * s) + ((b : ℝ) - a) * (u / s)
      = ((a : ℝ) * (a + 1) / 2 + ((b : ℝ) - a) * u) / s := by field_simp
  have e2 : (b : ℝ) * (b + 1) / (2 * s) = ((b : ℝ) * (b + 1) / 2) / s := by field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right key hs.le

theorem greedy_opt {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i) (t : ℕ)
    (k : Fin m → ℕ) (hk : ∑ i, k i = t) : posCost s (greedy s hm t) ≤ posCost s k := by
  set θ := ((greedy s hm t (gch s hm t) : ℝ) + 1) / s (gch s hm t)
  have hi : ∀ i, (greedy s hm t i : ℝ) * (greedy s hm t i + 1) / (2 * s i)
      + ((k i : ℝ) - greedy s hm t i) * θ ≤ (k i : ℝ) * (k i + 1) / (2 * s i) := fun i =>
    one_machine _ _ _ _ (hs i) (greedy_inv s hm hs t i (gch s hm t)) (argminIdx_spec s hm _ i)
  have hsum := sum_le_sum (fun i (_ : i ∈ univ) => hi i)
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib] at hsum
  have h0 : ∑ i, (k i : ℝ) - ∑ i, (greedy s hm t i : ℝ) = 0 := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, hk, greedy_sum, sub_self]
  rw [h0, zero_mul, add_zero] at hsum
  exact hsum

theorem Dq_eq_greedy {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i) (t : ℕ) :
    Dq s t = posCost s (greedy s hm t) := by
  unfold Dq
  apply le_antisymm
  · exact csInf_le ⟨posCost s (greedy s hm t), by rintro x ⟨k, hk, rfl⟩; exact greedy_opt s hm hs t k hk⟩
      ⟨greedy s hm t, greedy_sum s hm t, rfl⟩
  · exact le_csInf ⟨_, greedy s hm t, greedy_sum s hm t, rfl⟩
      (by rintro x ⟨k, hk, rfl⟩; exact greedy_opt s hm hs t k hk)

theorem Dq_le {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i) (k : Fin m → ℕ) :
    Dq s (∑ i, k i) ≤ posCost s k := by
  rw [Dq_eq_greedy s hm hs]; exact greedy_opt s hm hs _ k rfl

/-- Sum of ranks inside a finite set under an injective order. -/
theorem rank_sum_aux {ι : Type*} [DecidableEq ι] {α : Type*} [LinearOrder α] (f : ι → α)
    (hf : Function.Injective f) (A : Finset ι) :
    2 * ∑ a ∈ A, #(A.filter (fun b => f a ≤ f b)) = #A * (#A + 1) := by
  refine Finset.induction_on_max_value f A (by simp) ?_
  intro a s ha hmax ih
  have hlt : ∀ x ∈ s, f x < f a := fun x hx =>
    lt_of_le_of_ne (hmax x hx) (fun h => ha (hf h ▸ hx))
  rw [sum_insert ha, card_insert_of_notMem ha]
  have h1 : (insert a s).filter (fun b => f a ≤ f b) = {a} := by
    ext b
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | hb, hle⟩
      · rfl
      · exact absurd hle (not_le.mpr (hlt b hb))
    · rintro rfl; exact ⟨Or.inl rfl, le_rfl⟩
  have h2 : ∀ x ∈ s, #((insert a s).filter (fun b => f x ≤ f b)) =
      #(s.filter (fun b => f x ≤ f b)) + 1 := by
    intro x hx
    rw [filter_insert, if_pos (hmax x hx), card_insert_of_notMem]
    simp [ha]
  rw [h1, card_singleton, sum_congr rfl h2, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  nlinarith [ih]

/-- Number of jobs at or after `k` (in the order `x.2`) on the machine of `k`. -/
noncomputable def rank {n m : ℕ} (x : (Fin n → Fin m) × Equiv.Perm (Fin n)) (k : Fin n) : ℕ :=
  #(univ.filter fun j => x.1 k = x.1 j ∧ x.2 k ≤ x.2 j)

theorem total_eq {n m : ℕ} (p : Fin n → ℝ) (s : Fin m → ℝ)
    (x : (Fin n → Fin m) × Equiv.Perm (Fin n)) :
    ∑ j, schedCompl p s x j = ∑ k, p k * ((rank x k : ℝ) / s (x.1 k)) := by
  unfold schedCompl
  have h : ∀ j, (∑ k ∈ univ.filter (fun k => x.1 k = x.1 j ∧ x.2 k ≤ x.2 j), p k) / s (x.1 j)
      = ∑ k, if (x.1 k = x.1 j ∧ x.2 k ≤ x.2 j) then p k / s (x.1 k) else 0 := by
    intro j
    rw [sum_div, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [hk.1]
    · rfl
  rw [sum_congr rfl fun j _ => h j, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, rank]
  ring

theorem rank_local {n m : ℕ} (x : (Fin n → Fin m) × Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (i : Fin m) (a : Fin n) (ha : a ∈ A.filter (fun k => x.1 k = i)) :
    #((A.filter (fun k => x.1 k = i)).filter (fun b => x.2 a ≤ x.2 b)) ≤ rank x a := by
  apply card_le_card
  intro b hb
  simp only [mem_filter] at ha hb ⊢
  exact ⟨mem_univ _, by rw [ha.2, hb.1.2], hb.2⟩

theorem rank_local_eq {n m : ℕ} (x : (Fin n → Fin m) × Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (hcl : ∀ k ∈ A, ∀ k', x.2 k ≤ x.2 k' → k' ∈ A)
    (i : Fin m) (a : Fin n) (ha : a ∈ A.filter (fun k => x.1 k = i)) :
    #((A.filter (fun k => x.1 k = i)).filter (fun b => x.2 a ≤ x.2 b)) = rank x a := by
  unfold rank
  congr 1
  ext b
  simp only [mem_filter] at ha ⊢
  constructor
  · rintro ⟨⟨_, hb⟩, hle⟩
    exact ⟨mem_univ _, by rw [ha.2, hb], hle⟩
  · rintro ⟨_, hσ, hle⟩
    exact ⟨⟨hcl a ha.1 b hle, by rw [← hσ, ha.2]⟩, hle⟩

theorem fiber_sum {n m : ℕ} (s : Fin m → ℝ) (x : (Fin n → Fin m) × Equiv.Perm (Fin n))
    (A : Finset (Fin n)) (i : Fin m) :
    ∑ k ∈ A.filter (fun k => x.1 k = i), (rank x k : ℝ) / s (x.1 k)
      = ((∑ k ∈ A.filter (fun k => x.1 k = i), rank x k : ℕ) : ℝ) / s i := by
  rw [Nat.cast_sum, sum_div]
  refine sum_congr rfl fun k hk => ?_
  rw [(mem_filter.mp hk).2]

theorem S_ge {n m : ℕ} (s : Fin m → ℝ) (hs : ∀ i, 0 < s i)
    (x : (Fin n → Fin m) × Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    posCost s (fun i => #(A.filter (fun k => x.1 k = i)))
      ≤ ∑ k ∈ A, (rank x k : ℝ) / s (x.1 k) := by
  rw [← sum_fiberwise A x.1]
  unfold posCost
  refine sum_le_sum fun i _ => ?_
  rw [fiber_sum]
  have hr := rank_sum_aux x.2 x.2.injective (A.filter (fun k => x.1 k = i))
  have hle : 2 * ∑ a ∈ A.filter (fun k => x.1 k = i),
      #((A.filter (fun k => x.1 k = i)).filter (fun b => x.2 a ≤ x.2 b))
      ≤ 2 * ∑ a ∈ A.filter (fun k => x.1 k = i), rank x a :=
    Nat.mul_le_mul_left 2 (sum_le_sum fun a ha => rank_local x A i a ha)
  rw [hr] at hle
  have hle' : ((#(A.filter (fun k => x.1 k = i)) : ℕ) : ℝ) * (#(A.filter (fun k => x.1 k = i)) + 1)
      ≤ 2 * ((∑ a ∈ A.filter (fun k => x.1 k = i), rank x a : ℕ) : ℝ) := by exact_mod_cast hle
  rw [div_le_div_iff₀ (by linarith [hs i]) (hs i)]
  nlinarith [hs i]

theorem S_eq {n m : ℕ} (s : Fin m → ℝ) (x : (Fin n → Fin m) × Equiv.Perm (Fin n))
    (A : Finset (Fin n)) (hcl : ∀ k ∈ A, ∀ k', x.2 k ≤ x.2 k' → k' ∈ A) :
    posCost s (fun i => #(A.filter (fun k => x.1 k = i)))
      = ∑ k ∈ A, (rank x k : ℝ) / s (x.1 k) := by
  rw [← sum_fiberwise A x.1]
  unfold posCost
  refine sum_congr rfl fun i _ => ?_
  rw [fiber_sum]
  have hr := rank_sum_aux x.2 x.2.injective (A.filter (fun k => x.1 k = i))
  rw [sum_congr rfl fun a ha => rank_local_eq x A hcl i a ha] at hr
  have hr' : ((#(A.filter (fun k => x.1 k = i)) : ℕ) : ℝ) * (#(A.filter (fun k => x.1 k = i)) + 1)
      = 2 * ((∑ a ∈ A.filter (fun k => x.1 k = i), rank x a : ℕ) : ℝ) := by exact_mod_cast hr.symm
  rw [hr']
  field_simp


theorem telescope {n : ℕ} (p : Fin n → ℝ) (k : Fin n) :
    ∑ j ∈ univ.filter (fun j : Fin n => j ≤ k),
      (p j - (if h0 : (j : ℕ) = 0 then 0 else p ⟨(j : ℕ) - 1, by omega⟩)) = p k := by
  set P : ℕ → ℝ := fun t => if h : t < n then p ⟨t, h⟩ else 0 with hP
  set D : ℕ → ℝ := fun t => P t - if t = 0 then 0 else P (t - 1) with hD
  have hDj : ∀ j : Fin n, (p j - (if h0 : (j : ℕ) = 0 then 0 else p ⟨(j : ℕ) - 1, by omega⟩))
      = D j := by
    intro j
    simp only [hD, hP, dif_pos j.isLt]
    by_cases h0 : (j : ℕ) = 0
    · simp only [h0, dif_pos, if_true, sub_zero, dif_pos (show (0:ℕ) < n by omega)]
      exact congrArg p (Fin.ext h0)
    · rw [dif_neg h0, if_neg h0, dif_pos (by omega)]
  have htel : ∀ K, ∑ t ∈ range (K + 1), D t = P K := by
    intro K
    induction K with
    | zero => simp [hD]
    | succ K ih =>
      rw [sum_range_succ, ih]
      simp only [hD, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      ring
  rw [sum_filter]
  rw [sum_congr rfl fun j _ => by rw [hDj j]]
  have hsum : ∑ j : Fin n, (if j ≤ k then D j else 0)
      = ∑ t ∈ range n, (if t ≤ (k : ℕ) then D t else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => if t ≤ (k : ℕ) then D t else 0) n]
    refine sum_congr rfl fun j _ => ?_
    simp only [Fin.le_iff_val_le_val]
  rw [hsum, ← sum_filter]
  have hf : (range n).filter (fun t => t ≤ (k : ℕ)) = range ((k : ℕ) + 1) := by
    ext t; simp only [mem_filter, mem_range]; have := k.isLt; omega
  rw [hf, htel]
  simp [hP, k.isLt]

theorem incr_form {n : ℕ} (p : Fin n → ℝ) (w : Fin n → ℝ) :
    ∑ k, p k * w k = ∑ j : Fin n,
      (p j - (if h0 : (j : ℕ) = 0 then 0 else p ⟨(j : ℕ) - 1, by omega⟩)) *
        ∑ k ∈ univ.filter (fun k : Fin n => j ≤ k), w k := by
  simp_rw [mul_sum]
  conv_lhs => arg 2; ext k; rw [← telescope p k, sum_mul]
  exact sum_comm' (fun k j => by simp only [mem_filter, mem_univ, true_and]; tauto)

theorem greedy_counts {n m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (j : Fin n) (i : Fin m) :
    #((univ.filter (fun k : Fin n => j ≤ k)).filter
      (fun k : Fin n => gch s hm (n - 1 - (k : ℕ)) = i)) = greedy s hm (n - j) i := by
  rw [filter_filter, card_filter, greedy_eq_count]
  have hsum : ∑ k : Fin n, (if j ≤ k ∧ gch s hm (n - 1 - (k : ℕ)) = i then 1 else 0)
      = ∑ v ∈ range n, (if (j : ℕ) ≤ v ∧ gch s hm (n - 1 - v) = i then 1 else 0) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun v => if (j : ℕ) ≤ v ∧ gch s hm (n - 1 - v) = i then 1 else 0) n]
    refine sum_congr rfl fun k _ => ?_
    simp only [Fin.le_iff_val_le_val]
  rw [hsum, ← sum_range_reflect]
  have hj := j.isLt
  rw [show (range (n - j)) = (range n).filter (fun u => u < n - j) by
    ext u; simp only [mem_filter, mem_range]; omega]
  rw [sum_filter]
  refine sum_congr rfl fun u hu => ?_
  have hu' := mem_range.mp hu
  have e : n - 1 - (n - 1 - u) = u := by omega
  rw [e]
  by_cases h : u < n - j <;> by_cases hg : gch s hm u = i <;> simp [h, hg] <;> omega


theorem incr_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (hpm : Monotone p) (j : Fin n) :
    0 ≤ p j - (if h0 : (j : ℕ) = 0 then 0 else p ⟨(j : ℕ) - 1, by omega⟩) := by
  by_cases h0 : (j : ℕ) = 0
  · rw [dif_pos h0, sub_zero]; exact (hp j).le
  · rw [dif_neg h0, sub_nonneg]
    exact hpm (show (⟨(j : ℕ) - 1, by omega⟩ : Fin n) ≤ j from
      Fin.le_iff_val_le_val.mpr (Nat.sub_le _ _))

theorem card_Ici_filter {n : ℕ} (j : Fin n) :
    #(univ.filter (fun k : Fin n => j ≤ k)) = n - j := by
  rw [filter_le_eq_Ici, Fin.card_Ici]

theorem total_incr {n m : ℕ} (p : Fin n → ℝ) (s : Fin m → ℝ)
    (x : (Fin n → Fin m) × Equiv.Perm (Fin n)) :
    ∑ j, schedCompl p s x j = ∑ j : Fin n,
      (p j - (if h0 : (j : ℕ) = 0 then 0 else p ⟨(j : ℕ) - 1, by omega⟩)) *
        ∑ k ∈ univ.filter (fun k : Fin n => j ≤ k), (rank x k : ℝ) / s (x.1 k) := by
  rw [total_eq, incr_form]

theorem lemma1_main (m : ℕ) (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (n : ℕ) (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (hpm : Monotone p) :
    optTotal p s = ∑ j : Fin n,
      (p j - (if h0 : (j : ℕ) = 0 then 0 else p ⟨(j : ℕ) - 1, by omega⟩)) * Dq s (n - j) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  -- every schedule costs at least the right-hand side
  have hlow : ∀ x : (Fin n → Fin m) × Equiv.Perm (Fin n),
      ∑ j : Fin n, (p j - (if h0 : (j : ℕ) = 0 then 0 else p ⟨(j : ℕ) - 1, by omega⟩)) *
        Dq s (n - j) ≤ ∑ j, schedCompl p s x j := by
    intro x
    rw [total_incr]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (incr_nonneg p hp hpm j)
    have hc : ∑ i, #((univ.filter (fun k : Fin n => j ≤ k)).filter (fun k => x.1 k = i))
        = n - j := by
      rw [← card_eq_sum_card_fiberwise (f := x.1) (t := univ) (fun _ _ => mem_univ _),
        card_Ici_filter]
    rw [← hc]
    exact (Dq_le s hm hs _).trans (S_ge s hs x _)
  -- the greedy schedule attains it
  set x0 : (Fin n → Fin m) × Equiv.Perm (Fin n) :=
    (fun k : Fin n => gch s hm (n - 1 - (k : ℕ)), 1) with hx0
  have hx0eq : ∑ j, schedCompl p s x0 j = ∑ j : Fin n,
      (p j - (if h0 : (j : ℕ) = 0 then 0 else p ⟨(j : ℕ) - 1, by omega⟩)) * Dq s (n - j) := by
    rw [total_incr]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    have hcl : ∀ k ∈ univ.filter (fun k : Fin n => j ≤ k), ∀ k', x0.2 k ≤ x0.2 k' →
        k' ∈ univ.filter (fun k : Fin n => j ≤ k) := by
      intro k hk k' hle
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact hk.trans hle
    rw [← S_eq s x0 _ hcl, Dq_eq_greedy s hm hs]
    congr 1
    funext i
    exact greedy_counts s hm j i
  apply le_antisymm
  · rw [← hx0eq]
    exact ciInf_le ⟨_, by rintro _ ⟨x, rfl⟩; exact hlow x⟩ x0
  · exact le_ciInf hlow

end Zhang2026SptLpt.L1

open Finset Zhang2026SptLpt

/-- Lemma 1 of Zhang (2026) in increment form (classical: optimal total completion time on
uniformly related machines; Conway, Maxwell and Miller; Horowitz and Sahni). -/
theorem solution (m : ℕ) (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (n : ℕ) (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (hpm : Monotone p) :
    optTotal p s = ∑ j : Fin n,
      (p j - (if h0 : (j : ℕ) = 0 then 0 else p ⟨(j : ℕ) - 1, by omega⟩)) * Dq s (n - j) :=
  Zhang2026SptLpt.L1.lemma1_main m s hm hs n p hp hpm
