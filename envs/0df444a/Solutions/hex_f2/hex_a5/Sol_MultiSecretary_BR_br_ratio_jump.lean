-- Prove2me | solution 1 for MultiSecretary.BR.br_ratio_jump
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:11:26.361185+00:00
-- url     : https://prove2.me/submissions/a4f89735-e5ea-414d-b8ee-ed9ae6da5c2f

import Mathlib
import Definitions.hex_48.hex_cc.Def_MultiSecretary_BR_Model
import Definitions.hex_85.hex_7a.Def_MultiSecretary_BR_Policy
set_option autoImplicit false
namespace MultiSecretary.BR

open Finset

lemma T_le_one {m : ℕ} (I : Instance m) (j : Fin m) : I.T j ≤ 1 := by
  unfold Instance.T
  split_ifs with h
  · norm_num
  · have h1 : I.survival j + I.f j ≤ 1 := by
      unfold Instance.survival
      rw [← I.f_sum]
      have : (univ.filter (fun i => i < j)).sum I.f + I.f j
          = ((insert j (univ.filter (fun i => i < j))).sum I.f) := by
        rw [Finset.sum_insert (by simp)]; ring
      rw [this]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => (I.f_pos i).le)
    have := I.f_pos j
    linarith

lemma le_brIndex_one {m : ℕ} (I : Instance m) (j : Fin m) : j ≤ I.brIndex 1 := by
  unfold Instance.brIndex
  have hne : (univ.filter (fun j : Fin m => I.T j ≤ 1)).Nonempty := ⟨j, by simp [T_le_one]⟩
  rw [dif_pos hne]
  exact Finset.le_max' _ _ (by simp [T_le_one])

lemma budget_succ {m : ℕ} (I : Instance m) (n k : ℕ) (x : Fin n → Fin m) (t : ℕ) (ht : t < n) :
    (I.budget n k x (t+1) = I.budget n k x t ∧ ¬ (0 < I.budget n k x t ∧
        x ⟨t, ht⟩ ≤ I.brIndex ((I.budget n k x t : ℝ) / ((n : ℝ) - t)))) ∨
    (0 < I.budget n k x t ∧ I.budget n k x (t+1) + 1 = I.budget n k x t) := by
  have : I.budget n k x (t+1) = if 0 < I.budget n k x t ∧
          x ⟨t, ht⟩ ≤ I.brIndex ((I.budget n k x t : ℝ) / ((n : ℝ) - t)) then
        I.budget n k x t - 1 else I.budget n k x t := by
    rw [Instance.budget, dif_pos ht]
  by_cases h : 0 < I.budget n k x t ∧
          x ⟨t, ht⟩ ≤ I.brIndex ((I.budget n k x t : ℝ) / ((n : ℝ) - t))
  · right; rw [this, if_pos h]; exact ⟨h.1, by omega⟩
  · left; rw [this, if_neg h]; exact ⟨rfl, h⟩

lemma budget_bound {m : ℕ} (I : Instance m) (n k : ℕ) (hk : k ≤ n) (x : Fin n → Fin m) :
    ∀ t, t ≤ n → I.budget n k x t + t ≤ n := by
  intro t
  induction t with
  | zero => intro _; simpa [Instance.budget] using hk
  | succ t ih =>
    intro h
    have ht : t < n := h
    have ih' := ih ht.le
    rcases budget_succ I n k x t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]
      by_contra hc
      have heq : I.budget n k x t + t = n := by omega
      have hpos : 0 < I.budget n k x t := by omega
      apply h2
      refine ⟨hpos, ?_⟩
      have : ((I.budget n k x t : ℕ) : ℝ) / ((n : ℝ) - t) = 1 := by
        have hh : ((n : ℝ) - t) = (I.budget n k x t : ℝ) := by
          have : ((I.budget n k x t + t : ℕ) : ℝ) = n := by exact_mod_cast heq
          push_cast at this; linarith
        rw [hh]; exact div_self (by positivity)
      rw [this]; exact le_brIndex_one I _
    · omega

theorem main {m : ℕ} (I : Instance m) (n k : ℕ) (hk : k ≤ n) (δ : ℝ) (hδ : 0 < δ)
    (hδε : δ < I.eps) (x : Fin n → Fin m) (t : ℕ) (ht : (t : ℝ) ≤ (n : ℝ) - 2 / δ - 1) :
    |I.ratio n k x t - I.ratio n k x (t + 1)| ≤ δ / 2 := by
  have h2d : 0 < 2 / δ := by positivity
  have htn : t < n := by
    have : (t : ℝ) < n := by linarith
    exact_mod_cast this
  have hb := budget_bound I n k hk x t htn.le
  set K := I.budget n k x t with hK
  have hKr : (K : ℝ) + t ≤ n := by exact_mod_cast hb
  set N : ℝ := (n : ℝ) - t with hN
  have hN1 : 2 / δ + 1 ≤ N := by rw [hN]; linarith
  have hN2 : 2 / δ ≤ N - 1 := by linarith
  have hN1pos : 0 < N - 1 := by linarith
  have hNpos : 0 < N := by linarith
  have hKN : (K : ℝ) ≤ N := by rw [hN]; linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have key : 1 / (N - 1) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hN1pos (by norm_num)]
    have := (div_le_iff₀ hδ).mp hN2
    nlinarith
  have hr1 : I.ratio n k x t = K / N := rfl
  have hr2 : I.ratio n k x (t+1) = (I.budget n k x (t+1) : ℝ) / (N - 1) := by
    unfold Instance.ratio; congr 1; rw [hN]; push_cast; ring
  rw [hr1, hr2]
  have hle : K / (N * (N-1)) ≤ 1 / (N - 1) := by
    rw [div_le_div_iff₀ (by positivity) hN1pos]; nlinarith
  rcases budget_succ I n k x t htn with ⟨h1, _⟩ | ⟨h1, h2⟩
  · rw [h1]
    have : (K : ℝ) / N - K / (N - 1) = -(K / (N * (N-1))) := by field_simp; ring
    rw [this, abs_neg, abs_of_nonneg (by positivity)]
    linarith
  · have h2' : (I.budget n k x (t+1) : ℝ) = K - 1 := by
      have : (I.budget n k x (t+1) : ℝ) + 1 = K := by exact_mod_cast h2
      linarith
    rw [h2']
    have : (K : ℝ) / N - (K - 1) / (N - 1) = (N - K) / (N * (N-1)) := by field_simp; ring
    rw [this, abs_of_nonneg (by apply div_nonneg <;> nlinarith)]
    have : (N - K) / (N * (N-1)) ≤ 1 / (N - 1) := by
      rw [div_le_div_iff₀ (by positivity) hN1pos]; nlinarith
    linarith

end MultiSecretary.BR

open MultiSecretary.BR in
theorem solution {m : ℕ} (I : Instance m) (n k : ℕ) (hk : k ≤ n) (δ : ℝ) (hδ : 0 < δ)
    (hδε : δ < I.eps) (x : Fin n → Fin m) (t : ℕ) (ht : (t : ℝ) ≤ (n : ℝ) - 2 / δ - 1) :
    |I.ratio n k x t - I.ratio n k x (t + 1)| ≤ δ / 2 :=
  MultiSecretary.BR.main I n k hk δ hδ hδε x t ht
