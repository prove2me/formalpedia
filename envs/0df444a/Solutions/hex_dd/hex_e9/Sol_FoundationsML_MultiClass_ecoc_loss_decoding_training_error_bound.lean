-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_loss_decoding_training_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:52:59.95998+00:00
-- url     : https://prove2.me/submissions/8f3cac6f-e79f-45b6-b206-0cffb42e5dd4

import Mathlib

theorem solution {X Y : Type*} [DecidableEq Y] {m c : ℕ}
    (M : Y → Fin c → ℝ) (hM : ∀ r s, M r s = -1 ∨ M r s = 0 ∨ M r s = 1)
    (L : ℝ → ℝ) (hL0 : ∀ z, 0 ≤ L z) (hLsym : ∀ z, 2 * L 0 ≤ L z + L (-z))
    (ρ : ℝ) (hρ : ∀ r r', r ≠ r' → ρ ≤ ∑ s, (1 - M r s * M r' s) / 2)
    (f : Fin c → X → ℝ) (h : X → Y)
    (hdec : ∀ x l, ∑ s, L (M (h x) s * f s x) ≤ ∑ s, L (M l s * f s x))
    (x : Fin m → X) (y : Fin m → Y) :
    ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) * (ρ * L 0) ≤
      ∑ i, ∑ s, L (M (y i) s * f s (x i)) ∧
    (0 < m → 0 < c → 0 < L 0 → 0 < ρ →
      ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
        (c : ℝ) * ((1 / ((m : ℝ) * c)) * ∑ i, ∑ s, L (M (y i) s * f s (x i))) / (ρ * L 0)) := by
  have hcol : ∀ (a b z : ℝ), (a = -1 ∨ a = 0 ∨ a = 1) → (b = -1 ∨ b = 0 ∨ b = 1) →
      (1 - a * b) / 2 * L 0 ≤ (L (a * z) + L (b * z)) / 2 := by
    intro a b z ha hb
    have h0 := hL0 0
    have hz := hL0 z
    have hnz := hL0 (-z)
    have hs := hLsym z
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp only [neg_mul, one_mul, zero_mul, mul_neg, mul_one, mul_zero, neg_neg, neg_zero] <;>
      nlinarith
  have hpt : ∀ i, h (x i) ≠ y i → ρ * L 0 ≤ ∑ s, L (M (y i) s * f s (x i)) := by
    intro i hi
    have hD := hρ (y i) (h (x i)) (Ne.symm hi)
    have hsum : (∑ s, (1 - M (y i) s * M (h (x i)) s) / 2) * L 0 ≤
        ∑ s, (L (M (y i) s * f s (x i)) + L (M (h (x i)) s * f s (x i))) / 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun s _ => hcol _ _ _ (hM _ _) (hM _ _)
    have hd := hdec (x i) (y i)
    have hR : ∑ s, (L (M (y i) s * f s (x i)) + L (M (h (x i)) s * f s (x i))) / 2 =
        (∑ s, L (M (y i) s * f s (x i)) + ∑ s, L (M (h (x i)) s * f s (x i))) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [hR] at hsum
    have := mul_le_mul_of_nonneg_right hD (hL0 0)
    linarith
  have hmain : ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) * (ρ * L 0) ≤
      ∑ i, ∑ s, L (M (y i) s * f s (x i)) := by
    calc ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) * (ρ * L 0)
        = ∑ i ∈ Finset.univ.filter (fun i => h (x i) ≠ y i), ρ * L 0 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => h (x i) ≠ y i), ∑ s, L (M (y i) s * f s (x i)) :=
          Finset.sum_le_sum fun i hi => hpt i (Finset.mem_filter.1 hi).2
      _ ≤ ∑ i, ∑ s, L (M (y i) s * f s (x i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => Finset.sum_nonneg fun s _ => hL0 _
  refine ⟨hmain, fun hm hc hL hρ0 => ?_⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hpos : 0 < ρ * L 0 := mul_pos hρ0 hL
  rw [div_le_div_iff₀ hmR hpos]
  have : (c : ℝ) * ((1 / ((m : ℝ) * c)) * ∑ i, ∑ s, L (M (y i) s * f s (x i))) * m =
      ∑ i, ∑ s, L (M (y i) s * f s (x i)) := by
    field_simp
  rw [this]; exact hmain
