-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_loss_decoding_bound_zero_entries
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:21:42.879956+00:00
-- url     : https://prove2.me/submissions/9679044c-ad42-4c80-be2d-33e7fa567336

import Theorems.hex_dd.hex_e9.Thm_FoundationsML_MultiClass_ecoc_loss_decoding_training_error_bound

open FoundationsML.MultiClass

theorem solution {X Y : Type*} [DecidableEq Y] {m c : ℕ} (hm : 0 < m) (hc : 0 < c)
    (M : Y → Fin c → ℝ) (hM : ∀ r s, M r s = -1 ∨ M r s = 0 ∨ M r s = 1)
    (L : ℝ → ℝ) (hL0 : ∀ z, 0 ≤ L z) (hLsym : ∀ z, 2 * L 0 ≤ L z + L (-z)) (hLpos : 0 < L 0)
    (ρ : ℝ) (hρpos : 0 < ρ) (hρ : ∀ r r', r ≠ r' → ρ ≤ ∑ s, (1 - M r s * M r' s) / 2)
    (f : Fin c → X → ℝ) (h : X → Y)
    (hdec : ∀ x l, ∑ s, L (M (h x) s * f s x) ≤ ∑ s, L (M l s * f s x))
    (x : Fin m → X) (y : Fin m → Y) :
    ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
      ((c : ℝ) / ρ) * ((1 / ((m : ℝ) * c)) *
          ∑ i, ∑ s, (if M (y i) s = 0 then (1 : ℝ) else 0) +
        (1 / ((m : ℝ) * c)) *
          ∑ i, ∑ s, (if M (y i) s = 0 then (0 : ℝ) else L (M (y i) s * f s (x i)) / L 0)) := by
  obtain ⟨-, h2⟩ := ecoc_loss_decoding_training_error_bound M hM L hL0 hLsym ρ hρ f h hdec x y
  have hb := h2 hm hc hLpos hρpos
  have hsplit : ∑ i, ∑ s, L (M (y i) s * f s (x i)) = L 0 * (∑ i, ∑ s,
      ((if M (y i) s = 0 then (1 : ℝ) else 0) +
        (if M (y i) s = 0 then (0 : ℝ) else L (M (y i) s * f s (x i)) / L 0))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with h0
    · rw [h0, zero_mul]; ring
    · field_simp; ring
  rw [hsplit] at hb
  simp only [Finset.sum_add_distrib] at hb
  calc _ ≤ _ := hb
    _ = _ := by field_simp
