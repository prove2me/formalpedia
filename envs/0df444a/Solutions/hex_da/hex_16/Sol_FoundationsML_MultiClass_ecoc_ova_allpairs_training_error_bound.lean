-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_ova_allpairs_training_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:19:45.245124+00:00
-- url     : https://prove2.me/submissions/b216f626-a6e7-4be6-93db-f4038f5c49ba

import Theorems.hex_dd.hex_e9.Thm_FoundationsML_MultiClass_ecoc_loss_decoding_training_error_bound
import Theorems.hex_2f.hex_e3.Thm_FoundationsML_MultiClass_ecoc_ova_allpairs_code_distance

open FoundationsML.MultiClass

theorem solution {X : Type*} {k m : ℕ} (hm : 0 < m) (hk : 2 ≤ k)
    (L : ℝ → ℝ) (hL0 : ∀ z, 0 ≤ L z) (hLsym : ∀ z, 2 * L 0 ≤ L z + L (-z)) (hLpos : 0 < L 0)
    (x : Fin m → X) (y : Fin m → Fin k) :
    (∀ (f : Fin k → X → ℝ) (h : X → Fin k),
      (∀ x' l, ∑ s, L ((if h x' = s then (1 : ℝ) else -1) * f s x') ≤
        ∑ s, L ((if l = s then (1 : ℝ) else -1) * f s x')) →
      ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
        ((k : ℝ) / 2) * ((1 / ((m : ℝ) * k)) *
          ∑ i, ∑ s, L ((if y i = s then (1 : ℝ) else -1) * f s (x i))) / L 0) ∧
    (∀ (f : {p : Fin k × Fin k // p.1 < p.2} → X → ℝ) (h : X → Fin k),
      (∀ x' l, ∑ s, L ((if h x' = s.1.1 then (1 : ℝ) else if h x' = s.1.2 then -1 else 0) *
          f s x') ≤
        ∑ s, L ((if l = s.1.1 then (1 : ℝ) else if l = s.1.2 then -1 else 0) * f s x')) →
      ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
        ((k.choose 2 : ℝ) / (((k.choose 2 : ℕ) - 1 : ℝ) / 2 + 1)) *
          ((1 / ((m : ℝ) * (k.choose 2 : ℕ))) *
            ∑ i, ∑ s, L ((if y i = s.1.1 then (1 : ℝ) else if y i = s.1.2 then -1 else 0) *
              f s (x i))) / L 0) := by
  obtain ⟨hova, hap⟩ := ecoc_ova_allpairs_code_distance k
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · intro f h hdec
    have hM : ∀ (r s : Fin k), (if r = s then (1 : ℝ) else -1) = -1 ∨
        (if r = s then (1 : ℝ) else -1) = 0 ∨ (if r = s then (1 : ℝ) else -1) = 1 := by
      intro r s; split_ifs <;> simp
    obtain ⟨-, h2⟩ := ecoc_loss_decoding_training_error_bound
      (fun r s => if r = s then (1 : ℝ) else -1) hM L hL0 hLsym 2
      (fun r r' hne => (hova r r' hne).ge) f h hdec x y
    have := h2 hm (by omega) hLpos (by norm_num)
    calc _ ≤ _ := this
      _ = _ := by ring
  · intro f h hdec
    have hcard : Fintype.card {p : Fin k × Fin k // p.1 < p.2} = k.choose 2 := by
      rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
      have h1 : ∀ a : Fin k, (∑ b : Fin k, if a < b then 1 else 0) = k - 1 - (a : ℕ) := by
        intro a
        rw [← Finset.card_filter, ← Fin.card_Ioi]
        congr 1
        ext b; simp
      simp only [h1]
      rw [Fin.sum_univ_eq_sum_range (fun a => k - 1 - a) k, Nat.choose_two_right]
      have h2 : ∑ a ∈ Finset.range k, (k - 1 - a) = ∑ a ∈ Finset.range k, a := by
        have := Finset.sum_range_reflect (fun a => a) k
        simpa using this
      rw [h2, ← Finset.sum_range_id_mul_two, Nat.mul_div_cancel _ (by norm_num)]
    let e : {p : Fin k × Fin k // p.1 < p.2} ≃ Fin (k.choose 2) := (Fintype.equivFin {p : Fin k × Fin k // p.1 < p.2}).trans (finCongr hcard)
    let M' : Fin k → Fin (k.choose 2) → ℝ := fun r j =>
      if r = (e.symm j).1.1 then (1 : ℝ) else if r = (e.symm j).1.2 then -1 else 0
    let f' : Fin (k.choose 2) → X → ℝ := fun j => f (e.symm j)
    have hreindex : ∀ g : {p : Fin k × Fin k // p.1 < p.2} → ℝ, ∑ j, g (e.symm j) = ∑ s, g s := fun g =>
      Equiv.sum_comp e.symm g
    have hM : ∀ r j, M' r j = -1 ∨ M' r j = 0 ∨ M' r j = 1 := by
      intro r j; simp only [M']; split_ifs <;> simp
    have hρ : ∀ r r', r ≠ r' → (((k.choose 2 : ℕ) - 1 : ℝ) / 2 + 1) ≤
        ∑ j, (1 - M' r j * M' r' j) / 2 := by
      intro r r' hne
      rw [← hap r r' hne]
      exact le_of_eq (hreindex (fun s => (1 - (if r = s.1.1 then (1 : ℝ) else
        if r = s.1.2 then -1 else 0) * (if r' = s.1.1 then (1 : ℝ) else
        if r' = s.1.2 then -1 else 0)) / 2)).symm
    have hdec' : ∀ x' l, ∑ j, L (M' (h x') j * f' j x') ≤ ∑ j, L (M' l j * f' j x') := by
      intro x' l
      have e1 := hreindex (fun s => L ((if h x' = s.1.1 then (1 : ℝ) else
        if h x' = s.1.2 then -1 else 0) * f s x'))
      have e2 := hreindex (fun s => L ((if l = s.1.1 then (1 : ℝ) else
        if l = s.1.2 then -1 else 0) * f s x'))
      simp only [M', f']
      rw [e1, e2]; exact hdec x' l
    have hpos : (0 : ℝ) < ((k.choose 2 : ℕ) - 1 : ℝ) / 2 + 1 := by
      have : (0 : ℝ) ≤ (k.choose 2 : ℕ) := Nat.cast_nonneg _
      linarith
    have hc : 0 < k.choose 2 := Nat.choose_pos hk
    obtain ⟨-, h2⟩ := ecoc_loss_decoding_training_error_bound M' hM L hL0 hLsym _ hρ f' h
      hdec' x y
    have := h2 hm hc hLpos hpos
    have hsum : ∑ i, ∑ j, L (M' (y i) j * f' j (x i)) =
        ∑ i, ∑ s, L ((if y i = s.1.1 then (1 : ℝ) else if y i = s.1.2 then -1 else 0) *
          f s (x i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact hreindex (fun s => L ((if y i = s.1.1 then (1 : ℝ) else
        if y i = s.1.2 then -1 else 0) * f s (x i)))
    rw [hsum] at this
    calc _ ≤ _ := this
      _ = _ := by field_simp
