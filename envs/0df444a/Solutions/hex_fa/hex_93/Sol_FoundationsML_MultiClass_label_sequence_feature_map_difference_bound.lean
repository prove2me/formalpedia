-- Prove2me | solution 1 for FoundationsML.MultiClass.label_sequence_feature_map_difference_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:32:16.756821+00:00
-- url     : https://prove2.me/submissions/2a246c80-c303-4b6c-97d9-1471039aa8c5

import Mathlib

open Finset

namespace TJ25Aux

lemma ind_diff_sq {A : Type*} [Fintype A] [DecidableEq A] (a b : A) :
    ∑ x, ((if a = x then (1 : ℝ) else 0) - (if b = x then 1 else 0)) ^ 2 ≤ 2 := by
  have h : ∀ x, ((if a = x then (1 : ℝ) else 0) - (if b = x then 1 else 0)) ^ 2 ≤
      (if a = x then 1 else 0) + (if b = x then 1 else 0) := by
    intro x; split_ifs <;> norm_num
  refine (sum_le_sum fun x _ => h x).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]; simp; norm_num

/-- Cauchy–Schwarz over coordinates: the squared norm of a sum of `m` vectors is at most
`m` times the sum of their squared norms. -/
lemma norm_sq_sum_le {A : Type*} [Fintype A] (s : Finset ℕ) (g : ℕ → A → ℝ) :
    ∑ p, (∑ t ∈ s, g t p) ^ 2 ≤ s.card * ∑ t ∈ s, ∑ p, g t p ^ 2 := by
  calc ∑ p, (∑ t ∈ s, g t p) ^ 2 ≤ ∑ p, (s.card * ∑ t ∈ s, g t p ^ 2) :=
        sum_le_sum fun p _ => sq_sum_le_card_mul_sum_sq
    _ = s.card * ∑ t ∈ s, ∑ p, g t p ^ 2 := by rw [← mul_sum, sum_comm]

end TJ25Aux

open TJ25Aux

theorem solution {D K : ℕ} (T : ℕ) (Φ : ℕ → Fin D → ℝ) (η R : ℝ)
    (hR : ∀ t < T, ∑ d, Φ t d ^ 2 ≤ R ^ 2) (y y' : ℕ → Fin K) :
    let Ψ : (ℕ → Fin K) → (Fin D × Fin K) ⊕ (Fin K × Fin K) → ℝ := fun z =>
      Sum.elim (fun p => ∑ t ∈ range T, Φ t p.1 * (if z t = p.2 then 1 else 0))
        (fun q => η * ∑ t ∈ range (T - 1), (if z t = q.1 ∧ z (t + 1) = q.2 then 1 else 0))
    ∑ p, (Ψ y p - Ψ y' p) ^ 2 ≤ 2 * T ^ 2 * (R ^ 2 + η ^ 2) := by
  intro Ψ
  rw [Fintype.sum_sum_type]
  simp only [Ψ, Sum.elim_inl, Sum.elim_inr]
  -- emission part
  have hem : ∑ p : Fin D × Fin K, (∑ t ∈ range T, Φ t p.1 * (if y t = p.2 then 1 else 0) -
      ∑ t ∈ range T, Φ t p.1 * (if y' t = p.2 then 1 else 0)) ^ 2 ≤ 2 * T ^ 2 * R ^ 2 := by
    have e : ∀ p : Fin D × Fin K, ∑ t ∈ range T, Φ t p.1 * (if y t = p.2 then 1 else 0) -
        ∑ t ∈ range T, Φ t p.1 * (if y' t = p.2 then 1 else 0) =
        ∑ t ∈ range T, Φ t p.1 * ((if y t = p.2 then 1 else 0) - (if y' t = p.2 then 1 else 0)) := by
      intro p; rw [← sum_sub_distrib]; exact sum_congr rfl fun t _ => by ring
    simp_rw [e]
    refine (norm_sq_sum_le (range T) _).trans ?_
    have ht : ∀ t ∈ range T, ∑ p : Fin D × Fin K,
        (Φ t p.1 * ((if y t = p.2 then 1 else 0) - (if y' t = p.2 then 1 else 0))) ^ 2 ≤ 2 * R ^ 2 := by
      intro t htT
      rw [Fintype.sum_prod_type]
      have : ∀ d, ∑ k : Fin K, (Φ t d * ((if y t = k then 1 else 0) - (if y' t = k then 1 else 0))) ^ 2
          = Φ t d ^ 2 * ∑ k : Fin K, ((if y t = k then (1 : ℝ) else 0) - (if y' t = k then 1 else 0)) ^ 2 := by
        intro d; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      simp_rw [this]
      rw [← sum_mul]
      have h1 := hR t (mem_range.1 htT)
      have h2 := ind_diff_sq (y t) (y' t)
      have h3 : 0 ≤ ∑ d, Φ t d ^ 2 := sum_nonneg fun d _ => sq_nonneg _
      calc (∑ d, Φ t d ^ 2) * _ ≤ R ^ 2 * 2 := mul_le_mul h1 h2 (sum_nonneg fun k _ => sq_nonneg _)
            (h3.trans h1)
        _ = 2 * R ^ 2 := by ring
    calc ((range T).card : ℝ) * ∑ t ∈ range T, _ ≤ (T : ℝ) * ∑ t ∈ range T, 2 * R ^ 2 := by
          rw [card_range]; exact mul_le_mul_of_nonneg_left (sum_le_sum ht) (Nat.cast_nonneg _)
      _ = 2 * T ^ 2 * R ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  -- transition part
  have htr : ∑ q : Fin K × Fin K, (η * ∑ t ∈ range (T - 1), (if y t = q.1 ∧ y (t + 1) = q.2 then (1 : ℝ) else 0) -
      η * ∑ t ∈ range (T - 1), (if y' t = q.1 ∧ y' (t + 1) = q.2 then 1 else 0)) ^ 2 ≤ 2 * T ^ 2 * η ^ 2 := by
    have hc : ∀ (z : ℕ → Fin K) t (q : Fin K × Fin K),
        (if z t = q.1 ∧ z (t + 1) = q.2 then (1 : ℝ) else 0) = if (z t, z (t + 1)) = q then 1 else 0 := by
      intro z t q; congr 1; exact propext ⟨fun h => Prod.ext h.1 h.2, fun h => by rw [← h]; simp⟩
    simp_rw [hc]
    have e : ∀ q : Fin K × Fin K, η * ∑ t ∈ range (T - 1), (if (y t, y (t + 1)) = q then (1 : ℝ) else 0) -
        η * ∑ t ∈ range (T - 1), (if (y' t, y' (t + 1)) = q then 1 else 0) =
        η * ∑ t ∈ range (T - 1), ((if (y t, y (t + 1)) = q then (1 : ℝ) else 0) -
          (if (y' t, y' (t + 1)) = q then 1 else 0)) := by
      intro q; rw [← mul_sub, ← sum_sub_distrib]
    simp_rw [e, mul_pow]
    rw [← mul_sum]
    have hT : ((T - 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T 1
    have h := norm_sq_sum_le (range (T - 1)) (fun t q => (if (y t, y (t + 1)) = q then (1 : ℝ) else 0) -
          (if (y' t, y' (t + 1)) = q then 1 else 0))
    have hb : ((range (T - 1)).card : ℝ) * ∑ t ∈ range (T - 1), ∑ q : Fin K × Fin K,
        ((if (y t, y (t + 1)) = q then (1 : ℝ) else 0) - (if (y' t, y' (t + 1)) = q then 1 else 0)) ^ 2
        ≤ 2 * T ^ 2 := by
      calc _ ≤ ((T - 1 : ℕ) : ℝ) * ∑ t ∈ range (T - 1), (2 : ℝ) := by
            rw [card_range]
            exact mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ind_diff_sq _ _) (Nat.cast_nonneg _)
        _ = 2 * ((T - 1 : ℕ) : ℝ) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
        _ ≤ 2 * T ^ 2 := by
            have : 0 ≤ ((T - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
    calc η ^ 2 * _ ≤ η ^ 2 * (2 * T ^ 2) := mul_le_mul_of_nonneg_left (h.trans hb) (sq_nonneg η)
      _ = 2 * T ^ 2 * η ^ 2 := by ring
  linarith
