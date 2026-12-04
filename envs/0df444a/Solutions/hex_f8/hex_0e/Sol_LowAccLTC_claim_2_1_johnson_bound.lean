-- Prove2me | solution 1 for LowAccLTC.claim_2_1_johnson_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:49:03.448906+00:00
-- url     : https://prove2.me/submissions/06ff8f55-0ae6-49a2-945f-39deef0c7096

import Mathlib

open Finset

theorem johnson_core {A : Type*} [Fintype A] [DecidableEq A] (n : ℕ)
    (S : Finset (Fin n → A)) (g : Fin n → A) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1 / 4)
    (hdist : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' →
      1 - x ≤ ((univ.filter (fun i => c i ≠ c' i)).card : ℝ) / n)
    (hclose : ∀ c ∈ S,
      ((univ.filter (fun i => c i ≠ g i)).card : ℝ) / n ≤ 1 - 2 * Real.sqrt x) :
    (S.card : ℝ) ≤ 1 / Real.sqrt x := by
  set s := Real.sqrt x with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 hx0
  have hss : s * s = x := Real.mul_self_sqrt hx0.le
  have hs2 : s ≤ 1 / 2 := by nlinarith
  have hone : (1 : ℝ) ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : S.card ≤ 1 := Finset.card_le_one_of_subsingleton S
    have : (S.card : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hag : ∀ c d : Fin n → A, ((univ.filter (fun i => c i = d i)).card : ℝ) =
      n - (univ.filter (fun i => c i ≠ d i)).card := by
    intro c d
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (p := fun i => c i = d i)
    simp only [card_univ, Fintype.card_fin] at this
    rw [eq_sub_iff_add_eq]; exact_mod_cast this
  have hagS : ∀ c ∈ S, 2 * s * n ≤ ((univ.filter (fun i => c i = g i)).card : ℝ) := by
    intro c hc; rw [hag]; have := hclose c hc; rw [div_le_iff₀ hnR] at this; linarith
  have hagC : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' →
      ((univ.filter (fun i => c i = c' i)).card : ℝ) ≤ x * n := by
    intro c hc c' hc' hne; rw [hag]; have := hdist c hc c' hc' hne
    rw [le_div_iff₀ hnR] at this; linarith
  set m : Fin n → ℝ := fun i => ((S.filter (fun c => c i = g i)).card : ℝ) with hm_def
  set M : ℝ := ∑ c ∈ S, ((univ.filter (fun i => c i = g i)).card : ℝ) with hM_def
  have hM : (∑ i, m i) = M := by
    simp only [m, M, card_eq_sum_ones, sum_filter]; push_cast; exact sum_comm
  have hM2 : (∑ i, m i ^ 2) = ∑ c ∈ S, ∑ c' ∈ S,
      ((univ.filter (fun i => c i = g i ∧ c' i = g i)).card : ℝ) := by
    simp only [m, card_eq_sum_ones, sum_filter, sq]
    push_cast
    simp_rw [sum_mul_sum, ite_zero_mul_ite_zero, one_mul]
    rw [sum_comm]; refine sum_congr rfl fun c _ => ?_; rw [sum_comm]
  set L : ℝ := (S.card : ℝ) with hL_def
  have hpair : ∀ c ∈ S, ∑ c' ∈ S,
      ((univ.filter (fun i => c i = g i ∧ c' i = g i)).card : ℝ) ≤
        ((univ.filter (fun i => c i = g i)).card : ℝ) + (L - 1) * (x * n) := by
    intro c hc
    rw [← Finset.add_sum_erase S _ hc]
    have hdiag : (univ.filter (fun i => c i = g i ∧ c i = g i)) =
        univ.filter (fun i => c i = g i) := by simp
    rw [hdiag]
    have hoff : ∑ c' ∈ S.erase c,
        ((univ.filter (fun i => c i = g i ∧ c' i = g i)).card : ℝ) ≤
          ∑ c' ∈ S.erase c, x * n := by
      refine sum_le_sum fun c' hc' => ?_
      have hne : c' ≠ c := Finset.ne_of_mem_erase hc'
      have hmem : c' ∈ S := Finset.mem_of_mem_erase hc'
      refine le_trans ?_ (hagC c hc c' hmem hne.symm)
      exact_mod_cast card_le_card (fun i => by simp only [mem_filter, mem_univ, true_and]; rintro ⟨h1, h2⟩; rw [h1, h2])
    rw [sum_const, card_erase_of_mem hc, nsmul_eq_mul] at hoff
    have h1 : ((S.card - 1 : ℕ) : ℝ) = L - 1 := by
      rw [Nat.cast_sub (Finset.card_pos.2 ⟨c, hc⟩)]; simp [L]
    rw [h1] at hoff
    linarith
  have hsq : (∑ i, m i ^ 2) ≤ M + L * ((L - 1) * (x * n)) := by
    rw [hM2]
    calc _ ≤ ∑ c ∈ S, (((univ.filter (fun i => c i = g i)).card : ℝ) + (L - 1) * (x * n)) :=
          sum_le_sum hpair
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hCS : M ^ 2 ≤ n * (∑ i, m i ^ 2) := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := m)
    simpa [hM] using this
  have hMlow : L * (2 * s * n) ≤ M := by
    calc L * (2 * s * n) = ∑ c ∈ S, 2 * s * n := by rw [sum_const, nsmul_eq_mul]
      _ ≤ M := sum_le_sum hagS
  by_contra hcon
  push Not at hcon
  have hLs : 1 < L * s := by rwa [div_lt_iff₀ hs] at hcon
  have hL0 : 0 < L := by nlinarith
  set a := L * (2 * s * n) with ha
  have ha2 : 2 * n ≤ a := by nlinarith
  have hkey : a ^ 2 - n * a ≤ M ^ 2 - n * M := by nlinarith
  have h3 : a ^ 2 - n * a ≤ n * (L * ((L - 1) * (x * n))) := by nlinarith
  rw [ha, ← hss] at h3
  have h4 : (n : ℝ) ^ 2 * L * s * (3 * L * s - 2 + s) ≤ 0 := by nlinarith
  have h5 : 0 < (n : ℝ) ^ 2 * L * s := by positivity
  have h6 : 3 * L * s - 2 + s ≤ 0 := by
    by_contra h; push Not at h; nlinarith
  linarith

theorem johnson_part1 {A : Type*} [Fintype A] [DecidableEq A] (n : ℕ)
    (C : Set (Fin n → A)) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1 / 4)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
        1 - x ≤ ((Finset.univ.filter (fun i => c i ≠ c' i)).card : ℝ) / n)
    (g : Fin n → A) :
    ({c | c ∈ C ∧ ((Finset.univ.filter (fun i => c i ≠ g i)).card : ℝ) / n ≤
          1 - 2 * Real.sqrt x}.ncard : ℝ) ≤ 1 / Real.sqrt x := by
  classical
  set S : Finset (Fin n → A) := Finset.univ.filter (fun c => c ∈ C ∧
    ((Finset.univ.filter (fun i => c i ≠ g i)).card : ℝ) / n ≤ 1 - 2 * Real.sqrt x) with hS
  have hset : {c | c ∈ C ∧ ((Finset.univ.filter (fun i => c i ≠ g i)).card : ℝ) / n ≤
      1 - 2 * Real.sqrt x} = (S : Set (Fin n → A)) := by
    ext c; simp [S]
  rw [hset, Set.ncard_coe_finset]
  refine johnson_core n S g x hx0 hx1 ?_ ?_
  · intro c hc c' hc' hne
    exact hC c (Finset.mem_filter.1 hc).2.1 c' (Finset.mem_filter.1 hc').2.1 hne
  · intro c hc
    exact (Finset.mem_filter.1 hc).2.2

theorem solution {A : Type*} [Fintype A] [DecidableEq A] (n : ℕ)
    (C : Set (Fin n → A)) :
    (∀ x : ℝ, 0 < x → x ≤ 1 / 4 →
      (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
        1 - x ≤ ((Finset.univ.filter (fun i => c i ≠ c' i)).card : ℝ) / n) →
      ∀ g : Fin n → A,
        ({c | c ∈ C ∧ ((Finset.univ.filter (fun i => c i ≠ g i)).card : ℝ) / n ≤
          1 - 2 * Real.sqrt x}.ncard : ℝ) ≤ 1 / Real.sqrt x) ∧
    (∀ ε : ℝ, 0 < ε →
      (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
        1 - ε ^ 2 / 4 ≤ ((Finset.univ.filter (fun i => c i ≠ c' i)).card : ℝ) / n) →
      ∀ g : Fin n → A,
        ({c | c ∈ C ∧ ((Finset.univ.filter (fun i => c i ≠ g i)).card : ℝ) / n ≤ 1 - ε}.ncard : ℝ)
          ≤ 2 / ε) := by
  refine ⟨fun x hx0 hx1 hC g => johnson_part1 n C x hx0 hx1 hC g, ?_⟩
  intro ε hε hC g
  rcases le_or_gt ε 1 with hε1 | hε1
  · have hsq : Real.sqrt (ε ^ 2 / 4) = ε / 2 := by
      rw [show ε ^ 2 / 4 = (ε / 2) ^ 2 by ring]; exact Real.sqrt_sq (by linarith)
    have := johnson_part1 n C (ε ^ 2 / 4) (by positivity) (by nlinarith) hC g
    rw [hsq] at this
    have e1 : 1 - 2 * (ε / 2) = 1 - ε := by ring
    have e2 : 1 / (ε / 2) = 2 / ε := by field_simp
    rwa [e1, e2] at this
  · have hempty : {c | c ∈ C ∧ ((Finset.univ.filter (fun i => c i ≠ g i)).card : ℝ) / n ≤
        1 - ε} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun c hc => ?_
      have : (0 : ℝ) ≤ ((Finset.univ.filter (fun i => c i ≠ g i)).card : ℝ) / n := by positivity
      linarith [hc.2]
    rw [hempty, Set.ncard_empty]
    simp only [Nat.cast_zero]
    positivity
