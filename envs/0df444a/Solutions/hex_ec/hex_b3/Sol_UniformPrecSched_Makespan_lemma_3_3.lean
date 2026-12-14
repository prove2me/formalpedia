-- Prove2me | solution 1 for UniformPrecSched.Makespan.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:06:08.178308+00:00
-- url     : https://prove2.me/submissions/e30f509c-140d-4875-8b8a-8747571230c5

import Mathlib
import Definitions.hex_90.hex_0e.Def_UniformPrecSched_Makespan_Model
import Definitions.hex_05.hex_f2.Def_UniformPrecSched_Makespan_LP
set_option autoImplicit false

namespace UniformPrecSched.Makespan

lemma classSpeed_pos' {n m : ℕ} (I : Instance n m) (κ : Fin (numSpeeds I)) :
    0 < classSpeed I κ := by
  have h : classSpeed I κ ∈ speedSet I := Finset.orderEmbOfFin_mem _ _ _
  unfold speedSet at h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
  rw [← hi]; exact I.s_pos i

lemma pbar_nonneg {n m : ℕ} (I : Instance n m) (x : Fin (numSpeeds I) → Fin n → ℝ)
    (hx : ∀ κ j, 0 ≤ x κ j) (j : Fin n) : 0 ≤ pbar I x j := by
  unfold pbar
  refine Finset.sum_nonneg fun κ _ => ?_
  exact mul_nonneg (div_pos (I.p_pos j) (classSpeed_pos' I κ)).le (hx κ j)

lemma chain_aux {n m : ℕ} (I : Instance n m) (x : Fin (numSpeeds I) → Fin n → ℝ)
    (C : Fin n → ℝ) (D : ℝ) (hLP : LPFeasible I x C D) :
    ∀ N : ℕ, ∀ c : Finset (Fin n), c.card = N → IsJobChain I c → c.Nonempty →
      ∃ j ∈ c, ∑ i ∈ c, pbar I x i ≤ C j := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hLP
  intro N
  induction N with
  | zero => intro c hc _ hne; exact absurd (Finset.card_eq_zero.1 hc) hne.ne_empty
  | succ N ih =>
    intro c hc hch hne
    let f : Fin n → ℕ := fun i => (Finset.univ.filter fun i' => I.prec i' i).card
    have hf : ∀ i j, I.prec i j → f i < f j := by
      intro i j hij
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, ?_, ?_⟩
        · simp [hij]
        · simp [I.prec_irrefl]
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact I.prec_trans _ _ _ ha hij
    obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image c f hne
    have htop : ∀ i ∈ c, i ≠ j0 → I.prec i j0 := by
      intro i hi hne'
      rcases hch hi hj0 hne' with h | h
      · exact h
      · have := hf _ _ h
        have := hmax i hi
        omega
    have hsum : ∑ i ∈ c, pbar I x i = pbar I x j0 + ∑ i ∈ c.erase j0, pbar I x i :=
      (Finset.add_sum_erase c _ hj0).symm
    by_cases he : (c.erase j0) = ∅
    · refine ⟨j0, hj0, ?_⟩
      rw [hsum, he]; have := h3 j0; simp only [Finset.sum_empty, add_zero]; exact this
    · have hne2 : (c.erase j0).Nonempty := Finset.nonempty_iff_ne_empty.2 he
      have hcard : (c.erase j0).card = N := by
        rw [Finset.card_erase_of_mem hj0]; omega
      obtain ⟨j1, hj1, hle⟩ := ih _ hcard (hch.mono (by
        intro a ha; exact (Finset.mem_erase.1 ha).2 |> fun h => by simpa using h)) hne2
      have hj1c := (Finset.mem_erase.1 hj1)
      have := h4 j1 j0 (htop j1 hj1c.2 hj1c.1)
      refine ⟨j0, hj0, ?_⟩
      rw [hsum]
      have : pbar I x j0 ≤ C j0 - C j1 := h4 j1 j0 (htop j1 hj1c.2 hj1c.1)
      linarith

theorem main {n m : ℕ} (I : Instance n m) (x : Fin (numSpeeds I) → Fin n → ℝ)
    (C : Fin n → ℝ) (D : ℝ) (hLP : LPFeasible I x C D) :
    (∃ k, IsLPAssignment I x (Real.sqrt (numSpeeds I) + 1) k) ∧
      ∀ k, IsLPAssignment I x (Real.sqrt (numSpeeds I) + 1) k →
        ∀ c, IsJobChain I c → chainLength I k c ≤ (Real.sqrt (numSpeeds I) + 1) * D := by
  classical
  have hLP' := hLP
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hLP'
  set γ := Real.sqrt (numSpeeds I) + 1 with hγ
  have hγ1 : 1 ≤ γ := by have := Real.sqrt_nonneg (numSpeeds I : ℝ); linarith
  have hpos : ∀ j, 0 < pbar I x j := by
    intro j
    have hnn := pbar_nonneg I x h6 j
    rcases hnn.lt_or_eq with h | h
    · exact h
    · exfalso
      have hp := I.p_pos j
      have : ∀ κ, 0 < classSpeed I κ := classSpeed_pos' I
      unfold pbar at h
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun κ _ =>
        mul_nonneg (div_pos hp (this κ)).le (h6 κ j))).1 h.symm
      have : ∑ κ, x κ j = 0 := Finset.sum_eq_zero fun κ _ => by
        have := hz κ (Finset.mem_univ _)
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (div_pos hp (‹∀ κ, 0 < classSpeed I κ› κ)).ne'
        · exact h
      rw [h1 j] at this; exact one_ne_zero this
  have hgood : ∀ j, ∃ κ, κ ∉ badSet I x γ j := by
    intro j
    by_contra hcon
    push Not at hcon
    have hall : ∀ κ, γ * pbar I x j < I.p j / classSpeed I κ := by
      intro κ; have := hcon κ; simpa [badSet] using this
    obtain ⟨κ0, hκ0⟩ : ∃ κ, 0 < x κ j := by
      by_contra hh
      push Not at hh
      have : ∑ κ, x κ j ≤ 0 := Finset.sum_nonpos fun κ _ => hh κ
      rw [h1 j] at this; linarith
    have : γ * pbar I x j * ∑ κ, x κ j < ∑ κ, I.p j / classSpeed I κ * x κ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_lt_sum (fun κ _ => mul_le_mul_of_nonneg_right (hall κ).le (h6 κ j))
        ⟨κ0, Finset.mem_univ _, mul_lt_mul_of_pos_right (hall κ0) hκ0⟩
    rw [h1 j, mul_one] at this
    have h' : pbar I x j = ∑ κ, I.p j / classSpeed I κ * x κ j := rfl
    have := hpos j
    nlinarith
  constructor
  · have : ∀ j, ∃ κ, κ ∉ badSet I x γ j ∧ ∀ κ' ∉ badSet I x γ j,
        classSpeed I κ' * (classCount I κ' : ℝ) ≤ classSpeed I κ * (classCount I κ : ℝ) := by
      intro j
      have hne : ((Finset.univ : Finset (Fin (numSpeeds I))).filter fun κ => κ ∉ badSet I x γ j).Nonempty := by
        obtain ⟨κ, hκ⟩ := hgood j
        exact ⟨κ, by simp [hκ]⟩
      obtain ⟨κ, hκ, hmax⟩ := Finset.exists_max_image _
        (fun κ => classSpeed I κ * (classCount I κ : ℝ)) hne
      exact ⟨κ, (Finset.mem_filter.1 hκ).2, fun κ' h' => hmax κ' (by simp [h'])⟩
    choose k hk using this
    exact ⟨k, fun j => hk j⟩
  · intro k hk c hc
    have hD : 0 ≤ D := by
      have hK : 0 < numSpeeds I := by
        unfold numSpeeds speedSet
        apply Finset.card_pos.2
        exact ⟨I.s ⟨0, I.m_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have := h2 ⟨0, hK⟩
      have e : ∑ j, I.p j * x ⟨0, hK⟩ j ≥ 0 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (I.p_pos j).le (h6 _ j)
      have hc0 : 0 ≤ 1 / ((classCount I ⟨0, hK⟩ : ℝ) * classSpeed I ⟨0, hK⟩) :=
        div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (classSpeed_pos' I _).le)
      exact le_trans (mul_nonneg hc0 e) this
    unfold chainLength
    have hb : ∀ j ∈ c, I.p j / classSpeed I (k j) ≤ γ * pbar I x j := by
      intro j _
      have := (hk j).1
      simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
      exact this
    have h1' : ∑ j ∈ c, I.p j / classSpeed I (k j) ≤ γ * ∑ j ∈ c, pbar I x j := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hb
    have h2' : ∑ j ∈ c, pbar I x j ≤ D := by
      rcases c.eq_empty_or_nonempty with he | hne
      · rw [he]; simpa using hD
      · obtain ⟨j, _, hj⟩ := chain_aux I x C D hLP _ c rfl hc hne
        exact hj.trans (h5 j)
    calc _ ≤ γ * ∑ j ∈ c, pbar I x j := h1'
      _ ≤ γ * D := mul_le_mul_of_nonneg_left h2' (by linarith)

end UniformPrecSched.Makespan

theorem solution {n m : ℕ} (I : UniformPrecSched.Makespan.Instance n m)
    (x : Fin (UniformPrecSched.Makespan.numSpeeds I) → Fin n → ℝ)
    (C : Fin n → ℝ) (D : ℝ) (hLP : UniformPrecSched.Makespan.LPFeasible I x C D) :
    (∃ k, UniformPrecSched.Makespan.IsLPAssignment I x (Real.sqrt (UniformPrecSched.Makespan.numSpeeds I) + 1) k) ∧
      ∀ k, UniformPrecSched.Makespan.IsLPAssignment I x (Real.sqrt (UniformPrecSched.Makespan.numSpeeds I) + 1) k →
        ∀ c, UniformPrecSched.Makespan.IsJobChain I c → UniformPrecSched.Makespan.chainLength I k c ≤ (Real.sqrt (UniformPrecSched.Makespan.numSpeeds I) + 1) * D :=
  UniformPrecSched.Makespan.main I x C D hLP
