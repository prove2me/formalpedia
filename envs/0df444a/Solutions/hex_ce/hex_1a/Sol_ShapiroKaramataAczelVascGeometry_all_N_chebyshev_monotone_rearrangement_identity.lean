-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.all_N_chebyshev_monotone_rearrangement_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:18:26.864129+00:00
-- url     : https://prove2.me/submissions/111c2092-f74d-42b2-bbaa-93d9a3c83e4b

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (a b : Nat → Int) (N : Nat) :
    (N : Int) * sum1 (fun i => a i * b i) N - sum1 a N * sum1 b N
      = sumPairs (fun i j => (a i - a j) * (b i - b j)) N ∧
    ((∀ i j, 1 ≤ i → i < j → j ≤ N → 0 ≤ (a i - a j) * (b i - b j)) →
      sum1 a N * sum1 b N ≤ (N : Int) * sum1 (fun i => a i * b i) N) ∧
    ((∀ i j, 1 ≤ i → i < j → j ≤ N → (a i - a j) * (b i - b j) ≤ 0) →
      (N : Int) * sum1 (fun i => a i * b i) N ≤ sum1 a N * sum1 b N) := by
  have aux : ∀ (α β : Int) (n : Nat), sum1 (fun i => (a i - α) * (b i - β)) n
      = sum1 (fun i => a i * b i) n - β * sum1 a n - α * sum1 b n + (n : Int) * α * β := by
    intro α β n
    induction n with
    | zero => simp [sum1]
    | succ n ih =>
      simp only [sum1]
      rw [ih]
      have hc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hc]
      grind
  have key : ∀ n : Nat, (n : Int) * sum1 (fun i => a i * b i) n - sum1 a n * sum1 b n
      = sumPairs (fun i j => (a i - a j) * (b i - b j)) n := by
    intro n
    induction n with
    | zero => simp [sum1, sumPairs]
    | succ n ih =>
      simp only [sum1, sumPairs]
      rw [aux, ← ih]
      have hc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hc]
      grind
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
  have hs' : ∀ (f : Nat → Int) (n : Nat), (∀ k, 1 ≤ k → k ≤ n → f k ≤ 0) → sum1 f n ≤ 0 := by
    intro f n
    induction n with
    | zero => intro _; simp [sum1]
    | succ n ih =>
      intro h
      simp only [sum1]
      have := ih (fun k h1 h2 => h k h1 (by omega))
      have := h (n + 1) (by omega) (Nat.le_refl _)
      omega
  have hp : ∀ (g : Nat → Nat → Int) (n : Nat), (∀ i j, 1 ≤ i → i < j → j ≤ n → 0 ≤ g i j) → 0 ≤ sumPairs g n := by
    intro g n
    induction n with
    | zero => intro _; simp [sumPairs]
    | succ n ih =>
      intro h
      simp only [sumPairs]
      have := ih (fun i j h1 h2 h3 => h i j h1 h2 (by omega))
      have := hs (fun i => g i (n + 1)) n (fun k h1 h2 => h k (n + 1) h1 (by omega) (Nat.le_refl _))
      omega
  have hp' : ∀ (g : Nat → Nat → Int) (n : Nat), (∀ i j, 1 ≤ i → i < j → j ≤ n → g i j ≤ 0) → sumPairs g n ≤ 0 := by
    intro g n
    induction n with
    | zero => intro _; simp [sumPairs]
    | succ n ih =>
      intro h
      simp only [sumPairs]
      have := ih (fun i j h1 h2 h3 => h i j h1 h2 (by omega))
      have := hs' (fun i => g i (n + 1)) n (fun k h1 h2 => h k (n + 1) h1 (by omega) (Nat.le_refl _))
      omega
  have k := key N
  refine ⟨k, fun h => ?_, fun h => ?_⟩
  · have := hp _ N h
    omega
  · have := hp' _ N h
    omega
