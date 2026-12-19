-- Prove2me | solution 1 for magic_squares_pythagorean_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T13:17:00.018377+00:00
-- url     : https://prove2.me/submissions/05240fdc-1720-4dbc-8adb-940972663dc9

import Mathlib

theorem solution
    (classify : ∀ c d : ℕ, d < c ^ 2 →
      (IsSquare (c ^ 2 - d) ∧ IsSquare (c ^ 2 + d) ↔
        ∃ k z x y : ℕ, c = k * z ∧ d = k ^ 2 * x ∧
          x.Coprime y ∧ Odd y ∧ x ^ 2 + y ^ 2 = z ^ 4))
    (h2 : ∃ z x y : Fin 4 → ℕ,
      (∀ i, 0 < z i ∧ (x i).Coprime (y i) ∧ Odd (y i) ∧
        x i ^ 2 + y i ^ 2 = z i ^ 4) ∧
      let c := Finset.univ.lcm z
      let d := fun i => (c / z i) ^ 2 * x i
      0 < d 0 ∧ d 0 < d 1 ∧ d 1 ≠ 2 * d 0 ∧
        d 0 + d 1 = d 2 ∧ d 0 + d 3 = d 1) :
    ∃ m : Fin 3 → Fin 3 → ℕ, ∃ t : ℕ,
       m.Injective2 ∧
       (∀ i j, 0 < (m i j) ∧ IsSquare (m i j)) ∧
       (∀ i, ∑ j, m i j = t) ∧
       (∀ j, ∑ i, m i j = t) ∧
       m 0 0 + m 1 1 + m 2 2 = t ∧
       m 0 2 + m 1 1 + m 2 0 = t := by
  have assemble : ∀ (n a b : ℕ), 0 < a → a < b → b ≠ 2 * a → a + b < n → IsSquare n →
      (IsSquare (n - a) ∧ IsSquare (n + a)) →
      (IsSquare (n - b) ∧ IsSquare (n + b)) →
      (IsSquare (n - (a + b)) ∧ IsSquare (n + (a + b))) →
      (IsSquare (n - (b - a)) ∧ IsSquare (n + (b - a))) →
      ∃ m : Fin 3 → Fin 3 → ℕ, ∃ t : ℕ,
         m.Injective2 ∧
         (∀ i j, 0 < (m i j) ∧ IsSquare (m i j)) ∧
         (∀ i, ∑ j, m i j = t) ∧
         (∀ j, ∑ i, m i j = t) ∧
         m 0 0 + m 1 1 + m 2 2 = t ∧
         m 0 2 + m 1 1 + m 2 0 = t := by
    intro n a b ha hab hne hlt hn sa sb ss sd
    let m : Fin 3 → Fin 3 → ℕ :=
      ![![n + a,       n - (a + b), n + b],
        ![n + (b - a), n,           n - (b - a)],
        ![n - b,       n + (a + b), n - a]]
    let entries := [n + a, n - (a + b), n + b, n + (b - a), n,
      n - (b - a), n - b, n + (a + b), n - a]
    let idx : Fin 3 → Fin 3 → Fin 9 := ![![0, 1, 2], ![3, 4, 5], ![6, 7, 8]]
    have layout (i j : Fin 3) : m i j = entries.get (idx i j) := by
      fin_cases i <;> fin_cases j <;> rfl
    refine ⟨m, 3 * n, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have unique : entries.Nodup := by
        simp [entries]
        omega
      have hi : Function.Injective2 idx := by
        unfold Function.Injective2
        decide
      intro i i' j j' e
      rw [layout, layout] at e
      exact hi (unique.injective_get e)
    · intro i j
      rw [layout]
      have mem := List.get_mem entries (idx i j)
      generalize entries.get (idx i j) = v at mem ⊢
      simp [entries] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by omega, by tauto⟩
    · intro i
      fin_cases i <;> simp [m, Fin.sum_univ_three] <;> omega
    · intro j
      fin_cases j <;> simp [m, Fin.sum_univ_three] <;> omega
    · simp [m]; omega
    · simp [m]; omega
  obtain ⟨z, x, y, triples, relations⟩ := h2
  let c := Finset.univ.lcm z
  let d := fun i => (c / z i) ^ 2 * x i
  have hc : c ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ => (triples i).1.ne'
  have pair (i : Fin 4) : d i < c ^ 2 ∧
      IsSquare (c ^ 2 - d i) ∧ IsSquare (c ^ 2 + d i) := by
    obtain ⟨hz, hcop, hy, he⟩ := triples i
    have hd : z i ∣ c := Finset.dvd_lcm (Finset.mem_univ i)
    have hscale : c = c / z i * z i := (Nat.div_mul_cancel hd).symm
    have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hd) hz
    have hx : x i < z i ^ 2 := by
      apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [← pow_mul, show 2 * 2 = 4 by rfl, ← he]
      exact Nat.lt_add_of_pos_right (pow_pos hy.pos 2)
    have hlt : d i < c ^ 2 := by
      calc
        d i < (c / z i) ^ 2 * (z i) ^ 2 := Nat.mul_lt_mul_of_pos_left hx (pow_pos hpos 2)
        _ = c ^ 2 := by rw [← mul_pow, ← hscale]
    exact ⟨hlt, (classify c (d i) hlt).mpr ⟨c / z i, z i, x i, y i, hscale, rfl, hcop, hy, he⟩⟩
  obtain ⟨ha, hab, hne, hs, ht⟩ := relations
  have hsum : d 0 + d 1 = d 2 := hs
  have hdiff : d 1 - d 0 = d 3 := by
    have : d 0 + d 3 = d 1 := ht
    omega
  apply assemble (c ^ 2) (d 0) (d 1) ha hab hne _ ⟨c, pow_two c⟩ (pair 0).2 (pair 1).2
  · rw [hsum]; exact (pair 2).2
  · rw [hdiff]; exact (pair 3).2
  · rw [hsum]; exact (pair 2).1
