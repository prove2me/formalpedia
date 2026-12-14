-- Prove2me | solution 1 for GraphTensorCP.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:44:40.724168+00:00
-- url     : https://prove2.me/submissions/4dbec40b-e6e1-4d2c-a8e0-88eabb5556cf

import Mathlib

theorem w14_GraphTensorCP_lemma_4_9_oneD (g : ℕ → ℝ) (a S : ℕ) (ha : 1 ≤ a)
    (hc : ∀ b, 2 ≤ b → g (b + 1) + g (b - 1) ≤ 2 * g b) (ht : 3 * g a ≤ g (3 * a + S)) :
    ((2 * a + S + 2 : ℕ) : ℝ) * g a ≤ ((2 * a + S : ℕ) : ℝ) * g (a + 1) := by
  have inc : ∀ k, g (a + k + 1) - g (a + k) ≤ g (a + 1) - g a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hc (a + k + 1) (by omega)
      have e : a + k + 1 - 1 = a + k := by omega
      rw [e] at this
      have e2 : a + (k + 1) + 1 = a + k + 1 + 1 := by omega
      have e3 : a + (k + 1) = a + k + 1 := by omega
      rw [e2, e3]
      linarith
  have bd : ∀ k : ℕ, g (a + k) ≤ g a + k * (g (a + 1) - g a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := inc k
      have e3 : a + (k + 1) = a + k + 1 := by omega
      rw [e3]
      push_cast
      linarith
  have h := bd (2 * a + S)
  have e : a + (2 * a + S) = 3 * a + S := by omega
  rw [e] at h
  push_cast at h ⊢
  nlinarith

theorem w14_GraphTensorCP_lemma_4_9_step {n : ℕ} (hn3 : 3 ≤ n) (F : (Fin (n - 1) → ℕ) → ℝ)
    (hpos : ∀ a : Fin (n - 1) → ℕ, (∀ i, 0 < a i) → 0 < F a)
    (hconc : ∀ (j : Fin (n - 1)) (a : Fin (n - 1) → ℕ), (∀ i, 0 < a i) → ∀ b : ℕ, 2 ≤ b →
      F (Function.update a j (b + 1)) + F (Function.update a j (b - 1)) ≤
        2 * F (Function.update a j b))
    (htrip : ∀ (j : Fin (n - 1)) (a : Fin (n - 1) → ℕ), (∀ i, 0 < a i) → ∀ h : ℕ, 0 < h →
      3 * F (Function.update a j h) ≤
        F (Function.update a j (3 * h + ∑ i ∈ Finset.univ.erase j, (a i - 1))))
    (a : ℕ) (ha : 0 < a) (j : ℕ) (hj : j ≤ n - 1) :
    F (fun _ => a) * (1 + 2 / ((n : ℝ) * a)) ^ j ≤
      F (fun i : Fin (n - 1) => if i.val < j then a + 1 else a) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j < n - 1 := by omega
    specialize ih (by omega)
    set u : Fin (n - 1) → ℕ := fun i => if i.val < j then a + 1 else a with hu
    have upos : ∀ i, 0 < u i := by intro i; simp only [hu]; split_ifs <;> omega
    have e1 : Function.update u ⟨j, hj'⟩ a = u := by
      funext i
      by_cases h : i = ⟨j, hj'⟩
      · subst h; simp [hu]
      · simp [Function.update, h]
    have e2 : Function.update u ⟨j, hj'⟩ (a + 1) =
        fun i : Fin (n - 1) => if i.val < j + 1 then a + 1 else a := by
      funext i
      by_cases h : i = ⟨j, hj'⟩
      · subst h; simp
      · have h' : i.val ≠ j := fun hh => h (Fin.ext hh)
        simp only [Function.update, h, hu, dite_false]
        split_ifs <;> first | rfl | omega
    set S := ∑ i ∈ Finset.univ.erase (⟨j, hj'⟩ : Fin (n - 1)), (u i - 1) with hS
    have hSle : S ≤ (n - 1 - 1) * a := by
      have := Finset.sum_le_card_nsmul (Finset.univ.erase (⟨j, hj'⟩ : Fin (n - 1)))
        (fun i => u i - 1) a (by
          intro i _; simp only [hu]; split_ifs <;> omega)
      simpa [Finset.card_erase_of_mem] using this
    have key := w14_GraphTensorCP_lemma_4_9_oneD
      (fun h => F (Function.update u ⟨j, hj'⟩ h)) a S ha
      (fun b hb => hconc ⟨j, hj'⟩ u upos b hb)
      (htrip ⟨j, hj'⟩ u upos a ha)
    simp only [e1, e2] at key
    have hG : 0 < F u := hpos u upos
    have hSR : (S : ℝ) ≤ ((n : ℝ) - 2) * a := by
      have : ((S : ℕ) : ℝ) ≤ (((n - 1 - 1) * a : ℕ) : ℝ) := by exact_mod_cast hSle
      have e : ((n - 1 - 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        have : n - 1 - 1 = n - 2 := by omega
        rw [this, Nat.cast_sub (by omega)]; norm_num
      rw [Nat.cast_mul, e] at this
      exact this
    set G' := F (fun i : Fin (n - 1) => if i.val < j + 1 then a + 1 else a) with hG'
    push_cast at key
    have hc0 : (0 : ℝ) < 2 * a + S := by positivity
    have hna : (0 : ℝ) < (n : ℝ) * a := by positivity
    have hle : (2 * a + S : ℝ) ≤ n * a := by nlinarith
    have h1 : F u * (1 + 2 / ((n : ℝ) * a)) ≤ G' := by
      have h2 : F u * (1 + 2 / (2 * a + S : ℝ)) ≤ G' := by
        rw [← sub_nonneg]
        have : G' - F u * (1 + 2 / (2 * a + S : ℝ)) =
            ((2 * a + S) * G' - (2 * a + S + 2) * F u) / (2 * a + S : ℝ) := by
          field_simp
        rw [this]
        apply div_nonneg _ hc0.le
        linarith
      have h3 : 2 / ((n : ℝ) * a) ≤ 2 / (2 * a + S : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hc0 hle
      nlinarith
    have hρ : (0 : ℝ) ≤ 1 + 2 / ((n : ℝ) * a) := by positivity
    calc F (fun _ => a) * (1 + 2 / ((n : ℝ) * a)) ^ (j + 1)
        = (F (fun _ => a) * (1 + 2 / ((n : ℝ) * a)) ^ j) * (1 + 2 / ((n : ℝ) * a)) := by ring
      _ ≤ F u * (1 + 2 / ((n : ℝ) * a)) := mul_le_mul_of_nonneg_right ih hρ
      _ ≤ G' := h1

theorem solution {n : ℕ} (hn3 : 3 ≤ n) (F : (Fin (n - 1) → ℕ) → ℝ)
    (hpos : ∀ a : Fin (n - 1) → ℕ, (∀ i, 0 < a i) → 0 < F a)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (n - 1))) (a : Fin (n - 1) → ℕ), (∀ i, 0 < a i) →
      F (a ∘ σ) = F a)
    (hone : F (fun _ => 1) = 1)
    (hconc : ∀ (j : Fin (n - 1)) (a : Fin (n - 1) → ℕ), (∀ i, 0 < a i) → ∀ b : ℕ, 2 ≤ b →
      F (Function.update a j (b + 1)) + F (Function.update a j (b - 1)) ≤
        2 * F (Function.update a j b))
    (htrip : ∀ (j : Fin (n - 1)) (a : Fin (n - 1) → ℕ), (∀ i, 0 < a i) → ∀ h : ℕ, 0 < h →
      3 * F (Function.update a j h) ≤
        F (Function.update a j (3 * h + ∑ i ∈ Finset.univ.erase j, (a i - 1)))) :
    ∀ a : ℕ, 0 < a → (a : ℝ) ^ ((2 * ((n : ℝ) - 1)) / n) ≤ F (fun _ => a) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => simp [hone]
  | succ a ha ih =>
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have st := w14_GraphTensorCP_lemma_4_9_step hn3 F hpos hconc htrip a ha (n - 1) le_rfl
    have e : (fun i : Fin (n - 1) => if i.val < n - 1 then a + 1 else a) = fun _ => a + 1 := by
      funext i; simp [i.isLt]
    rw [e] at st
    refine le_trans ?_ st
    set ρ : ℝ := 1 + 2 / ((n : ℝ) * a) with hρ
    set ex : ℝ := (2 * ((n : ℝ) - 1)) / n with hex
    have hex0 : 0 ≤ ex := by rw [hex]; apply div_nonneg <;> linarith
    have hρ1 : (1 : ℝ) ≤ ρ := by rw [hρ]; have : (0:ℝ) ≤ 2 / ((n : ℝ) * a) := by positivity
                                 linarith
    have hb : 1 + 1 / (a : ℝ) ≤ ρ ^ ((n : ℝ) / 2) := by
      have := one_add_mul_self_le_rpow_one_add (s := 2 / ((n : ℝ) * a)) (p := (n : ℝ) / 2)
        (by have : (0:ℝ) ≤ 2 / ((n : ℝ) * a) := by positivity
            linarith) (by linarith)
      have e : (n : ℝ) / 2 * (2 / ((n : ℝ) * a)) = 1 / a := by field_simp
      rw [e] at this
      exact this
    have hpow : ρ ^ (n - 1) = (ρ ^ ((n : ℝ) / 2)) ^ ex := by
      rw [← Real.rpow_mul (by linarith)]
      have : (n : ℝ) / 2 * ex = ((n - 1 : ℕ) : ℝ) := by
        rw [hex, Nat.cast_sub (by omega)]; field_simp; simp
      rw [this, Real.rpow_natCast]
    have hsplit : ((a + 1 : ℕ) : ℝ) ^ ex = (a : ℝ) ^ ex * (1 + 1 / (a : ℝ)) ^ ex := by
      rw [← Real.mul_rpow (by linarith) (by positivity)]
      congr 1
      push_cast; field_simp
    rw [hsplit, hpow]
    have h1 : (1 + 1 / (a : ℝ)) ^ ex ≤ (ρ ^ ((n : ℝ) / 2)) ^ ex :=
      Real.rpow_le_rpow (by positivity) hb hex0
    have h0 : (0 : ℝ) ≤ (1 + 1 / (a : ℝ)) ^ ex := by positivity
    have hF : 0 ≤ F (fun _ => a) := (hpos _ (fun _ => ha)).le
    calc (a : ℝ) ^ ex * (1 + 1 / (a : ℝ)) ^ ex ≤ F (fun _ => a) * (1 + 1 / (a : ℝ)) ^ ex :=
          mul_le_mul_of_nonneg_right ih h0
      _ ≤ F (fun _ => a) * (ρ ^ ((n : ℝ) / 2)) ^ ex := mul_le_mul_of_nonneg_left h1 hF
