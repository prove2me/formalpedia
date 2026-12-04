-- Prove2me | solution 1 for OptimalRLS.Minimax.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:14:20.03759+00:00
-- url     : https://prove2.me/submissions/dd58687c-e4bc-4844-adfe-d19c986d548f

import Mathlib

open Finset

/-- A Hamming ball of radius `< m/4` in `2^{Fin m}` has at most `(9/5)^m` points. -/
theorem optimalRLS_ball_card (m : ℕ) :
    (((univ : Finset (Finset (Fin m))).filter (fun T => 4 * T.card < m)).card : ℝ) ≤
      (9 / 5 : ℝ) ^ m := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  calc (∑ T ∈ (univ : Finset (Finset (Fin m))).filter (fun T => 4 * T.card < m), ((1 : ℕ) : ℝ))
      ≤ ∑ T ∈ (univ : Finset (Finset (Fin m))).filter (fun T => 4 * T.card < m),
          (6 / 5 : ℝ) ^ m * (1 / 2 : ℝ) ^ T.card := by
        apply Finset.sum_le_sum
        intro T hT
        simp only [mem_filter, mem_univ, true_and] at hT
        have h1 : (2 : ℝ) ^ T.card ≤ (6 / 5 : ℝ) ^ m := by
          calc (2 : ℝ) ^ T.card ≤ ((6 / 5 : ℝ) ^ 4) ^ T.card := by
                apply pow_le_pow_left₀ (by norm_num) (by norm_num)
            _ = (6 / 5 : ℝ) ^ (4 * T.card) := by rw [← pow_mul]
            _ ≤ (6 / 5 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
        simpa using h1
    _ ≤ ∑ T ∈ (univ : Finset (Fin m)).powerset, (6 / 5 : ℝ) ^ m * (1 / 2 : ℝ) ^ T.card := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro T _; simp
        · intros; positivity
    _ = (6 / 5 : ℝ) ^ m * (3 / 2 : ℝ) ^ m := by
        rw [← Finset.mul_sum]
        congr 1
        have := Finset.sum_pow_mul_eq_add_pow (1 / 2 : ℝ) (1 : ℝ) (univ : Finset (Fin m))
        simp only [one_pow, mul_one, card_univ, Fintype.card_fin] at this
        rw [this]; norm_num
    _ = (9 / 5 : ℝ) ^ m := by rw [← mul_pow]; norm_num

theorem solution :
    ∀ m : ℕ, 16 < m → ∃ N : ℕ, ∃ σ : Fin N → Fin m → ℝ,
      (∀ i k, σ i k = 1 ∨ σ i k = -1) ∧
      (∀ i j, i ≠ j → (m : ℝ) ≤ ∑ k, (σ i k - σ j k) ^ 2) ∧
      Real.exp ((m : ℝ) / 24) ≤ N := by
  intro m hm
  set P : Finset (Finset (Finset (Fin m))) := (univ : Finset (Finset (Finset (Fin m)))).filter
    (fun S => ∀ T ∈ S, ∀ U ∈ S, T ≠ U → m ≤ 4 * (symmDiff T U).card) with hP
  have hPne : P.Nonempty := ⟨∅, by simp [hP]⟩
  obtain ⟨S, hSP, hSmax⟩ := Finset.exists_max_image P Finset.card hPne
  have hS : ∀ T ∈ S, ∀ U ∈ S, T ≠ U → m ≤ 4 * (symmDiff T U).card := by
    simpa [hP] using hSP
  -- maximality: every point is close to the code
  have hcover : ∀ T : Finset (Fin m), ∃ U ∈ S, 4 * (symmDiff T U).card < m := by
    intro T
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    have hTS : T ∉ S := by
      intro hT
      have := hcon T hT
      simp at this
      omega
    have hins : insert T S ∈ P := by
      simp only [hP, mem_filter, mem_univ, true_and]
      intro A hA B hB hAB
      rw [mem_insert] at hA hB
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · exact absurd rfl hAB
      · exact hcon B hB
      · rw [symmDiff_comm]; exact hcon A hA
      · exact hS A hA B hB hAB
    have := hSmax _ hins
    rw [card_insert_of_notMem hTS] at this
    omega
  set ball0 := (univ : Finset (Finset (Fin m))).filter (fun T => 4 * T.card < m)
  have hcov2 : (univ : Finset (Finset (Fin m))) ⊆
      S.biUnion (fun U => ball0.image (fun T => symmDiff T U)) := by
    intro T _
    obtain ⟨U, hU, hTU⟩ := hcover T
    rw [mem_biUnion]
    refine ⟨U, hU, mem_image.2 ⟨symmDiff T U, by simp [ball0, hTU], ?_⟩⟩
    rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]
  have hcount : (2 : ℝ) ^ m ≤ S.card * (9 / 5 : ℝ) ^ m := by
    have h1 := card_le_card hcov2
    have h2 := card_biUnion_le (s := S) (t := fun U => ball0.image (fun T => symmDiff T U))
    have h3 : ∀ U ∈ S, (ball0.image (fun T => symmDiff T U)).card ≤ ball0.card :=
      fun U _ => card_image_le
    have h4 := Finset.sum_le_sum h3
    rw [sum_const, smul_eq_mul] at h4
    have h5 : (univ : Finset (Finset (Fin m))).card ≤ S.card * ball0.card := by omega
    rw [card_univ, Fintype.card_finset, Fintype.card_fin] at h5
    have h6 : ((2 ^ m : ℕ) : ℝ) ≤ ((S.card * ball0.card : ℕ) : ℝ) := by exact_mod_cast h5
    push_cast at h6
    calc (2 : ℝ) ^ m ≤ S.card * ball0.card := h6
      _ ≤ S.card * (9 / 5 : ℝ) ^ m := by
        apply mul_le_mul_of_nonneg_left (optimalRLS_ball_card m) (by positivity)
  refine ⟨S.card, fun i k => if k ∈ (S.equivFin.symm i : Finset (Fin m)) then 1 else -1,
    ?_, ?_, ?_⟩
  · intro i k
    by_cases h : k ∈ (S.equivFin.symm i : Finset (Fin m)) <;> simp [h]
  · intro i j hij
    have hne : (S.equivFin.symm i : Finset (Fin m)) ≠ (S.equivFin.symm j : Finset (Fin m)) := by
      intro h
      exact hij (S.equivFin.symm.injective (Subtype.ext h))
    have key := hS _ (S.equivFin.symm i).2 _ (S.equivFin.symm j).2 hne
    set A := (S.equivFin.symm i : Finset (Fin m))
    set B := (S.equivFin.symm j : Finset (Fin m))
    have hsum : ∑ k, ((if k ∈ A then (1 : ℝ) else -1) - (if k ∈ B then 1 else -1)) ^ 2 =
        4 * ((symmDiff A B).card : ℝ) := by
      have : ∀ k, ((if k ∈ A then (1 : ℝ) else -1) - (if k ∈ B then 1 else -1)) ^ 2 =
          4 * (if k ∈ symmDiff A B then 1 else 0) := by
        intro k
        simp only [Finset.mem_symmDiff]
        by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB] <;> norm_num
      rw [Finset.sum_congr rfl (fun k _ => this k), ← Finset.mul_sum, Finset.sum_boole]
      simp
    rw [hsum]
    exact_mod_cast key
  · -- N ≥ (10/9)^m ≥ e^{m/24}
    have hN : (10 / 9 : ℝ) ^ m ≤ S.card := by
      have h95 : (0 : ℝ) < (9 / 5) ^ m := by positivity
      rw [show (10 / 9 : ℝ) ^ m = 2 ^ m / (9 / 5) ^ m by rw [← div_pow]; norm_num,
        div_le_iff₀ h95]
      exact hcount
    have he : Real.exp (1 / 24) ≤ 10 / 9 := by
      have h := Real.add_one_le_exp (-(1 / 24))
      rw [Real.exp_neg] at h
      have hpos := Real.exp_pos (1 / 24)
      rw [le_inv_comm₀ (by norm_num) hpos] at h
      linarith [show (-(1 / 24 : ℝ) + 1)⁻¹ = 24 / 23 by norm_num]
    calc Real.exp ((m : ℝ) / 24) = Real.exp (1 / 24) ^ m := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (10 / 9 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le he m
      _ ≤ S.card := hN
