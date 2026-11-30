-- Prove2me | solution 1 for IDPDilation.base_delta_gadget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:43:26.584129+00:00
-- url     : https://prove2.me/submissions/4990317c-27c7-4e4f-be2f-7dae30466933

import Mathlib

namespace IDPDilation.BDGAux

theorem sum_digits (Δ N : ℕ) : ∀ m : ℕ, ∑ j : Fin m, (N / Δ ^ (j : ℕ) % Δ) * Δ ^ (j : ℕ) = N % Δ ^ m
  | 0 => by simp [Nat.mod_one]
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_digits Δ N m, Nat.mod_pow_succ (b := Δ) (x := N) (k := m)]
    ring

theorem row_eq (m Δ N : ℕ) (v : Fin m → ℝ) (i : Fin m) (hi : i.val ≠ 0) :
    ∑ j : Fin m, ((if i.val = 0 then ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℤ)
          else if j.val + 1 = i.val then (Δ : ℤ) else if j = i then -1 else 0 : ℤ) : ℝ) * v j
      = Δ * v ⟨i.val - 1, by omega⟩ - v i := by
  let ip : Fin m := ⟨i.val - 1, by omega⟩
  have hip : ip.val + 1 = i.val := by simp [ip]; omega
  have hne : ip ≠ i := by intro h; rw [Fin.ext_iff] at h; simp [ip] at h; omega
  simp only [hi, if_false]
  rw [Fintype.sum_eq_add ip i hne]
  · simp only [hip, if_true, hne, if_false, show ¬ (i.val + 1 = i.val) by omega, Int.cast_natCast,
      Int.cast_neg, Int.cast_one]
    ring
  · intro j hj
    have hj1 : j ≠ i := hj.2
    have hj2 : j.val + 1 ≠ i.val := by
      intro h; apply hj.1; ext; simp [ip]; omega
    simp [hj1, hj2]

theorem row0_eq (m Δ N : ℕ) (v : Fin m → ℝ) (i : Fin m) (hi : i.val = 0) :
    ∑ j : Fin m, ((if i.val = 0 then ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℤ)
          else if j.val + 1 = i.val then (Δ : ℤ) else if j = i then -1 else 0 : ℤ) : ℝ) * v j
      = ∑ j : Fin m, ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℝ) * v j := by
  simp only [hi, if_true, Int.cast_natCast]

theorem powers (m Δ : ℕ) (hm : 1 ≤ m) (v : Fin m → ℝ)
    (h : ∀ i : Fin m, (hi : i.val ≠ 0) → v i = Δ * v ⟨i.val - 1, by omega⟩) :
    ∀ j : Fin m, v j = (Δ : ℝ) ^ (j : ℕ) * v ⟨0, hm⟩ := by
  intro ⟨j, hj⟩
  induction j with
  | zero => simp
  | succ j ih =>
    have := h ⟨j + 1, hj⟩ (by simp)
    simp only [Nat.add_sub_cancel] at this
    rw [this, ih (by omega), pow_succ]; ring

end IDPDilation.BDGAux

open IDPDilation.BDGAux in
theorem solution (m Δ N : ℕ) (hm : 1 ≤ m) (hN : N < Δ ^ m) (x1 x2 : ℝ)
    (hx1 : 0 ≤ x1) :
    x2 = N * x1 ↔ ∃ v : Fin m → ℝ, v ⟨0, hm⟩ = x1 ∧ (∀ j, 0 ≤ v j) ∧
      ∀ i : Fin m, ∑ j : Fin m,
        ((if i.val = 0 then ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℤ)
          else if j.val + 1 = i.val then (Δ : ℤ) else if j = i then -1 else 0 : ℤ) : ℝ) * v j
        - (if i.val = 0 then x2 else 0) = 0 := by
  have hdig : ∑ j : Fin m, ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℝ) * (Δ : ℝ) ^ (j : ℕ) = N := by
    have := sum_digits Δ N m
    rw [Nat.mod_eq_of_lt hN] at this
    exact_mod_cast this
  have hsum : ∀ v : Fin m → ℝ, (∀ j : Fin m, v j = (Δ : ℝ) ^ (j : ℕ) * v ⟨0, hm⟩) →
      ∑ j : Fin m, ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℝ) * v j = N * v ⟨0, hm⟩ := by
    intro v hv
    rw [← hdig, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hv j]; ring
  constructor
  · intro h2
    refine ⟨fun j => (Δ : ℝ) ^ (j : ℕ) * x1, by simp, fun j => by positivity, fun i => ?_⟩
    by_cases hi : i.val = 0
    · rw [row0_eq m Δ N _ i hi, hsum _ (fun j => by simp)]
      simp [hi, h2]
    · rw [row_eq m Δ N _ i hi]
      simp only [hi, if_false, sub_zero]
      have : (Δ : ℝ) ^ (i : ℕ) = Δ * Δ ^ (i.val - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; ring
  · rintro ⟨v, hv0, _, hv⟩
    have hp : ∀ i : Fin m, (hi : i.val ≠ 0) → v i = Δ * v ⟨i.val - 1, by omega⟩ := by
      intro i hi
      have := hv i
      rw [row_eq m Δ N _ i hi] at this
      simp only [hi, if_false, sub_zero] at this
      linarith
    have := hv ⟨0, hm⟩
    rw [row0_eq m Δ N _ _ rfl, hsum v (powers m Δ hm v hp)] at this
    simp only [if_true] at this
    rw [← hv0]; linarith
