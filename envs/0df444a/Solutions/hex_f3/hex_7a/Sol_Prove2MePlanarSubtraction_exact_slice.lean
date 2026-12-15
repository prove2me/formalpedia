-- Prove2me | solution 1 for Prove2MePlanarSubtraction.exact_slice
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:51:54.432905+00:00
-- url     : https://prove2.me/submissions/9fd4b06a-f4be-44fa-8a28-a86ab1c717eb

import Definitions.hex_16.hex_bd.Def_Prove2MePlanarSubtraction

open Prove2MePlanarSubtraction

open scoped BigOperators

def PA (n y : ℕ) : Prop := n = 0 ∨ Odd ((n-1).choose (y+1))
def PB (n y : ℕ) : Prop := n = 0 ∨ Odd ((n-1).choose y)

def PP (x y : ℕ) : Prop :=
  if x % 69 ≤ 5 ∨ x % 69 = 18 then False
  else if x % 69 = 19 then ¬ PA (x/69) y ∨ ¬ PB (x/69) y
  else if x % 69 = 27 then ¬ PA (x/69) y ∨ PB (x/69) y
  else if x % 69 = 48 then PA (x/69) y ∨ ¬ PB (x/69) y
  else if x % 69 = 55 then Odd ((x/69).choose (y+1))
  else True

theorem hmod (m c : ℕ) : (69*m + c) % 69 = c % 69 := by omega
theorem hdiv (m c : ℕ) : (69*m + c) / 69 = m + c / 69 := by omega
theorem hle {k a b : ℕ} (h : k ≤ b) : (k ≤ a + b) ↔ True := by simp; omega

def RHS (x y : ℕ) : Prop :=
    (6 ≤ x ∧ ¬PP (x-6) y) ∨ (7 ≤ x ∧ ¬PP (x-7) y) ∨ (8 ≤ x ∧ ¬PP (x-8) y) ∨ (12 ≤ x ∧ ¬PP (x-12) y) ∨
    (20 ≤ x ∧ ¬PP (x-20) y) ∨ (28 ≤ x ∧ ¬PP (x-28) y) ∨ (29 ≤ x ∧ ¬PP (x-29) y) ∨ (33 ≤ x ∧ ¬PP (x-33) y) ∨
    (38 ≤ x ∧ ¬PP (x-38) y) ∨ (41 ≤ x ∧ ¬PP (x-41) y) ∨ (49 ≤ x ∧ ¬PP (x-49) y) ∨ (57 ≤ x ∧ ¬PP (x-57) y) ∨
    (63 ≤ x ∧ ¬PP (x-63) y) ∨ (33 ≤ x ∧ 1 ≤ y ∧ ¬PP (x-33) (y-1)) ∨ (62 ≤ x ∧ 1 ≤ y ∧ ¬PP (x-62) (y-1))

set_option maxHeartbeats 0 in
theorem key00 (r : ℕ) (hr : r < 69) : PP r 0 ↔ RHS r 0 := by
  unfold RHS
  interval_cases r <;> simp only [PP] <;> norm_num [PA, PB]

set_option maxHeartbeats 0 in
theorem key01 (r y : ℕ) (hr : r < 69) : PP r (y+1) ↔ RHS r (y+1) := by
  unfold RHS
  interval_cases r <;> simp only [PP] <;> norm_num [PA, PB]

set_option maxHeartbeats 0 in
theorem key10 (m c : ℕ) (hc1 : 69 ≤ c) (hc2 : c < 138) : PP (69*m+c) 0 ↔ RHS (69*m+c) 0 := by
  unfold RHS
  interval_cases c
  all_goals (simp only [PP]; norm_num [PA, PB, hmod, hdiv, hle, Nat.add_sub_assoc])
  all_goals (try simp only [← Nat.not_odd_iff_even, Nat.choose_succ_succ', Nat.odd_add, Nat.odd_add_one])
  all_goals tauto

set_option maxHeartbeats 0 in
theorem key11 (m c y : ℕ) (hc1 : 69 ≤ c) (hc2 : c < 138) : PP (69*m+c) (y+1) ↔ RHS (69*m+c) (y+1) := by
  unfold RHS
  interval_cases c
  all_goals (simp only [PP]; norm_num [PA, PB, hmod, hdiv, hle, Nat.add_sub_assoc])
  all_goals (try simp only [← Nat.not_odd_iff_even, Nat.choose_succ_succ', Nat.odd_add, Nat.odd_add_one])
  all_goals tauto

theorem key (x y : ℕ) : PP x y ↔
    (6 ≤ x ∧ ¬PP (x-6) y) ∨ (7 ≤ x ∧ ¬PP (x-7) y) ∨ (8 ≤ x ∧ ¬PP (x-8) y) ∨ (12 ≤ x ∧ ¬PP (x-12) y) ∨
    (20 ≤ x ∧ ¬PP (x-20) y) ∨ (28 ≤ x ∧ ¬PP (x-28) y) ∨ (29 ≤ x ∧ ¬PP (x-29) y) ∨ (33 ≤ x ∧ ¬PP (x-33) y) ∨
    (38 ≤ x ∧ ¬PP (x-38) y) ∨ (41 ≤ x ∧ ¬PP (x-41) y) ∨ (49 ≤ x ∧ ¬PP (x-49) y) ∨ (57 ≤ x ∧ ¬PP (x-57) y) ∨
    (63 ≤ x ∧ ¬PP (x-63) y) ∨ (33 ≤ x ∧ 1 ≤ y ∧ ¬PP (x-33) (y-1)) ∨ (62 ≤ x ∧ 1 ≤ y ∧ ¬PP (x-62) (y-1)) := by
  show PP x y ↔ RHS x y
  obtain ⟨n, r, hr, rfl⟩ : ∃ n r, r < 69 ∧ x = 69*n + r := ⟨x/69, x%69, Nat.mod_lt _ (by norm_num), by omega⟩
  rcases n with _ | m
  · simp only [Nat.mul_zero, Nat.zero_add]
    rcases y with _ | y
    · exact key00 r hr
    · exact key01 r y hr
  · have e : 69 * (m+1) + r = 69 * m + (r + 69) := by omega
    rw [e]
    rcases y with _ | y
    · exact key10 m (r+69) (by omega) (by omega)
    · exact key11 m (r+69) y (by omega) (by omega)

theorem wins_unfold (x y : ℕ) : Wins x y ↔ ∃ d : ℕ×ℕ, Move d ∧ 0 < d.1 ∧ d.1 ≤ x ∧ d.2 ≤ y ∧ ¬ Wins (x-d.1) (y-d.2) := by
  unfold Wins
  rw [Nat.strongRecOn_eq]
  constructor
  · rintro ⟨d, hm, ⟨h1, h2⟩, h3, h4⟩; exact ⟨d, hm, h1, h2, h3, h4⟩
  · rintro ⟨d, hm, h1, h2, h3, h4⟩; exact ⟨d, hm, ⟨h1, h2⟩, h3, h4⟩
theorem move_iff (x y : ℕ) (F : ℕ → ℕ → Prop) :
    (∃ d : ℕ×ℕ, Move d ∧ 0 < d.1 ∧ d.1 ≤ x ∧ d.2 ≤ y ∧ F (x-d.1) (y-d.2)) ↔
    (6 ≤ x ∧ F (x-6) y) ∨ (7 ≤ x ∧ F (x-7) y) ∨ (8 ≤ x ∧ F (x-8) y) ∨ (12 ≤ x ∧ F (x-12) y) ∨
    (20 ≤ x ∧ F (x-20) y) ∨ (28 ≤ x ∧ F (x-28) y) ∨ (29 ≤ x ∧ F (x-29) y) ∨ (33 ≤ x ∧ F (x-33) y) ∨
    (38 ≤ x ∧ F (x-38) y) ∨ (41 ≤ x ∧ F (x-41) y) ∨ (49 ≤ x ∧ F (x-49) y) ∨ (57 ≤ x ∧ F (x-57) y) ∨
    (63 ≤ x ∧ F (x-63) y) ∨ (33 ≤ x ∧ 1 ≤ y ∧ F (x-33) (y-1)) ∨ (62 ≤ x ∧ 1 ≤ y ∧ F (x-62) (y-1)) := by
  simp only [Move, Prod.exists, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, hm, h0, h1, h2, h3⟩
    rcases hm with ⟨hb, ha⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · subst hb
      simp only [Nat.sub_zero] at h3
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
    · simp_all
    · simp_all
  · rintro (h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14)
    · exact ⟨6, 0, Or.inl ⟨rfl, by simp⟩, by norm_num, h0.1, Nat.zero_le _, by simpa using h0.2⟩
    · exact ⟨7, 0, Or.inl ⟨rfl, by simp⟩, by norm_num, h1.1, Nat.zero_le _, by simpa using h1.2⟩
    · exact ⟨8, 0, Or.inl ⟨rfl, by simp⟩, by norm_num, h2.1, Nat.zero_le _, by simpa using h2.2⟩
    · exact ⟨12, 0, Or.inl ⟨rfl, by simp⟩, by norm_num, h3.1, Nat.zero_le _, by simpa using h3.2⟩
    · exact ⟨20, 0, Or.inl ⟨rfl, by simp⟩, by norm_num, h4.1, Nat.zero_le _, by simpa using h4.2⟩
    · exact ⟨28, 0, Or.inl ⟨rfl, by simp⟩, by norm_num, h5.1, Nat.zero_le _, by simpa using h5.2⟩
    · exact ⟨29, 0, Or.inl ⟨rfl, by simp⟩, by norm_num, h6.1, Nat.zero_le _, by simpa using h6.2⟩
    · exact ⟨33, 0, Or.inl ⟨rfl, by simp⟩, by norm_num, h7.1, Nat.zero_le _, by simpa using h7.2⟩
    · exact ⟨38, 0, Or.inl ⟨rfl, by simp⟩, by norm_num, h8.1, Nat.zero_le _, by simpa using h8.2⟩
    · exact ⟨41, 0, Or.inl ⟨rfl, by simp⟩, by norm_num, h9.1, Nat.zero_le _, by simpa using h9.2⟩
    · exact ⟨49, 0, Or.inl ⟨rfl, by simp⟩, by norm_num, h10.1, Nat.zero_le _, by simpa using h10.2⟩
    · exact ⟨57, 0, Or.inl ⟨rfl, by simp⟩, by norm_num, h11.1, Nat.zero_le _, by simpa using h11.2⟩
    · exact ⟨63, 0, Or.inl ⟨rfl, by simp⟩, by norm_num, h12.1, Nat.zero_le _, by simpa using h12.2⟩
    · exact ⟨33, 1, Or.inr (Or.inl ⟨rfl, rfl⟩), by norm_num, h13.1, h13.2.1, h13.2.2⟩
    · exact ⟨62, 1, Or.inr (Or.inr ⟨rfl, rfl⟩), by norm_num, h14.1, h14.2.1, h14.2.2⟩

theorem wins_iff (x : ℕ) : ∀ y, Wins x y ↔ PP x y := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y
    have h1 : ∀ s z, 0 < s → (s ≤ x ∧ ¬ Wins (x-s) z ↔ s ≤ x ∧ ¬ PP (x-s) z) :=
      fun s z hs => and_congr_right (fun hsx => not_congr (ih _ (by omega) z))
    have h2 : ∀ s, 0 < s → (s ≤ x ∧ 1 ≤ y ∧ ¬ Wins (x-s) (y-1) ↔ s ≤ x ∧ 1 ≤ y ∧ ¬ PP (x-s) (y-1)) :=
      fun s hs => and_congr_right (fun hsx => and_congr_right (fun _ => not_congr (ih _ (by omega) _)))
    rw [wins_unfold, key, move_iff x y (fun a b => ¬ Wins a b)]
    rw [h1 6 y (by norm_num), h1 7 y (by norm_num), h1 8 y (by norm_num), h1 12 y (by norm_num), h1 20 y (by norm_num), h1 28 y (by norm_num), h1 29 y (by norm_num), h1 33 y (by norm_num), h1 38 y (by norm_num), h1 41 y (by norm_num), h1 49 y (by norm_num), h1 57 y (by norm_num), h1 63 y (by norm_num), h2 33 (by norm_num), h2 62 (by norm_num)]

theorem solution (n y : ℕ) : Wins (69*n+55) y ↔ Odd (n.choose (y+1)) := by
  rw [wins_iff]
  simp only [PP, hmod, hdiv]
  norm_num
