-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a279118
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:18.461694+00:00
-- url     : https://prove2.me/submissions/c0c393e3-5de5-4bc7-a706-ca2d9c0d6668

import Mathlib
import Definitions.hex_3d.hex_34.Def_Sublemma_Rem_oeis_a279118

set_option autoImplicit false

open Problem
open PowerSeries

namespace A279118Proof
open Problem PowerSeries

def B : ℕ → Bool | 0 => false | t + 1 => !B t

lemma S (t : ℕ) (x y : ℤ) : state (t + 1) (x, y) = rule (state t (x, y))
    ((state t (x + 1, y)).toNat + (state t (x - 1, y)).toNat +
      (state t (x, y + 1)).toNat + (state t (x, y - 1)).toNat) := by
  rw [state]; simp only [nbrs, List.countP_cons, List.countP_nil]
  cases state t (x + 1, y) <;> cases state t (x - 1, y) <;> cases state t (x, y + 1) <;>
    cases state t (x, y - 1) <;> rfl

lemma L (t : ℕ) : ∀ x y : ℤ, t < x + y ∨ t < x - y ∨ t < y - x ∨ t < -x - y →
    state t (x, y) = B t := by
  induction t with
  | zero => intro x y h; simp [state, B]; omega
  | succ t ih =>
    intro x y h; push_cast at h
    rw [S, ih x y (by omega), ih (x + 1) y (by omega), ih (x - 1) y (by omega),
      ih x (y + 1) (by omega), ih x (y - 1) (by omega), B]; cases B t <;> rfl

lemma Y (t : ℕ) : ∀ x y, state t (x, -y) = state t (x, y) := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    intro x y
    rw [S, S, ih, ih, ih, show -y + 1 = -(y - 1) by ring, show -y - 1 = -(y + 1) by ring, ih, ih]
    congr 1; ac_rfl

lemma H (t : ℕ) : ∀ x : ℤ, state t (x, 0) = if x.natAbs ≤ t then !B t else B t := by
  induction t with
  | zero => simp [state, B]
  | succ t ih =>
    intro x
    rw [S, ih, ih, ih, zero_add, zero_sub, Y t x 1, B]
    by_cases h : t < x + 1 ∨ t < x - 1 ∨ t < 1 - x ∨ t < -x - 1
    · rw [L t x 1 h]; cases h' : B t <;> split_ifs <;>
        first | rfl | omega | (cases (by omega : t = 0); cases h')
    · cases state t (x, 1) <;> cases B t <;> split_ifs <;> first | rfl | omega

lemma V (n : ℕ) : (a n : ℚ) = if B n then 0 else (10 ^ (n + 1) - 1) / 9 := by
  rw [a, Finset.sum_congr rfl fun k hk => by rw [H, if_pos (α := Bool)]; simp at hk; omega]
  cases B n
  · have := geom_sum₂_mul (1 : ℚ) 10 (n + 1)
    simp at this ⊢; linarith
  · simp

lemma R (m : ℕ) : (a (m + 4) : ℚ) = 101 * a (m + 2) - 100 * a m := by
  simp [V, B]; cases B m <;> simp
  ring

lemma G : A = (10 * X ^ 2 + 1) * (100 * X ^ 4 - 101 * X ^ 2 + 1)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp), mul_comm, ← map_ofNat C 100, ← map_ofNat C 101,
    ← map_ofNat C 10]
  ext n
  rcases n with _ | _ | _ | _ | n <;>
    simp [sub_mul, add_mul, mul_assoc, coeff_X_pow_mul', coeff_X_pow, A, V, B]
  all_goals norm_num
  cases B n <;> norm_num; ring

end A279118Proof

open Problem A279118Proof in
theorem solution :
    (∀ n : ℕ, 3 < n → (a n : ℤ) = 101 * a (n - 2) - 100 * a (n - 4)) ∧
    A = (10 * X ^ 2 + 1) * (100 * X ^ 4 - 101 * X ^ 2 + 1)⁻¹ := by
  refine ⟨fun n h => ?_, G⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  exact_mod_cast R m
