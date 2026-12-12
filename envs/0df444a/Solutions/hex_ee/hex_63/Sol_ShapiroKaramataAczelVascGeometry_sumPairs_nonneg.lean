-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.sumPairs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:13:04.890264+00:00
-- url     : https://prove2.me/submissions/bb05d5d3-2789-4792-b041-6c1142a2b9eb

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution {g : Nat → Nat → Int} :
    ∀ n : Nat, (∀ i j, 1 ≤ i → i < j → j ≤ n → 0 ≤ g i j) → 0 ≤ sumPairs g n := by
  have hs : ∀ (f : Nat → Int) (n : Nat), (∀ k, 1 ≤ k → k ≤ n → 0 ≤ f k) → 0 ≤ sum1 f n := by
    intro f n
    induction n with
    | zero => intro _; simp [sum1]
    | succ n ih =>
      intro h
      simp only [sum1]
      have := ih (fun k h1 h2 => h k h1 (by omega))
      have := h (n + 1) (by omega) (Nat.le_refl _)
      omega
  intro n
  induction n with
  | zero => intro _; simp [sumPairs]
  | succ n ih =>
    intro h
    simp only [sumPairs]
    have := ih (fun i j h1 h2 h3 => h i j h1 h2 (by omega))
    have := hs (fun i => g i (n + 1)) n (fun k h1 h2 => h k (n + 1) h1 (by omega) (Nat.le_refl _))
    omega
