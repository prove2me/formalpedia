-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.bellman_all_N_minkowski_lorentz_triangle
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:19:51.454113+00:00
-- url     : https://prove2.me/submissions/bda87f61-7367-4654-b911-8aa4fa5fc1c7

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (a b : Nat → Int) (a₀ b₀ : Int) (N : Nat)
    (ha0 : 0 ≤ a₀) (hb0 : 0 ≤ b₀)
    (ha_cone : sum1 (fun i => a i ^ 2) N ≤ a₀ ^ 2)
    (hb_cone : sum1 (fun i => b i ^ 2) N ≤ b₀ ^ 2) :
    let Qa := a₀ ^ 2 - sum1 (fun i => a i ^ 2) N;
    let Qb := b₀ ^ 2 - sum1 (fun i => b i ^ 2) N;
    let Qab := (a₀ + b₀) ^ 2 - sum1 (fun i => (a i + b i) ^ 2) N;
    let Bab := a₀ * b₀ - sum1 (fun i => a i * b i) N;
    Qab - Qa - Qb = 2 * Bab ∧
    0 ≤ Qab - Qa - Qb ∧
    4 * Qa * Qb ≤ (Qab - Qa - Qb) ^ 2 := by
  have sq : ∀ t : Int, 0 ≤ t ^ 2 := by
    intro t
    have e : t ^ 2 = t * t := by grind
    rw [e]
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have sqz : ∀ t : Int, t ^ 2 = 0 → t = 0 := by
    intro t h
    have e : t * t = 0 := by grind
    rcases Int.mul_eq_zero.mp e with h | h <;> exact h
  have pz : ∀ p t : Int, 0 < p → p * t ^ 2 = 0 → t = 0 := by
    intro p t hp h
    rcases Int.mul_eq_zero.mp h with h | h
    · omega
    · exact sqz t h
  have aux : ∀ (α β : Int) (n : Nat), sum1 (fun i => (a i * β - α * b i) ^ 2) n
      = β ^ 2 * sum1 (fun i => a i ^ 2) n + α ^ 2 * sum1 (fun i => b i ^ 2) n - 2 * α * β * sum1 (fun i => a i * b i) n := by
    intro α β n
    induction n with
    | zero => simp [sum1]
    | succ n ih =>
      simp only [sum1]
      rw [ih]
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
  have hsp : ∀ (g : Nat → Nat → Int) (n : Nat), (∀ i j, 0 ≤ g i j) → 0 ≤ sumPairs g n := by
    intro g n hg
    induction n with
    | zero => simp [sumPairs]
    | succ n ih =>
      simp only [sumPairs]
      have := hs (fun i => g i (n + 1)) n (fun k _ _ => hg k (n + 1))
      omega
  have key : ∀ n, sum1 (fun i => a i ^ 2) n * sum1 (fun i => b i ^ 2) n - (sum1 (fun i => a i * b i) n) ^ 2
      = sumPairs (fun i j => (a i * b j - a j * b i) ^ 2) n := by
    intro n
    induction n with
    | zero => simp [sum1, sumPairs]
    | succ n ih =>
      simp only [sum1, sumPairs]
      rw [aux, ← ih]
      grind
  have lag : (sum1 (fun i => a i * b i) N) ^ 2 ≤ sum1 (fun i => a i ^ 2) N * sum1 (fun i => b i ^ 2) N := by
    have := key N
    have := hsp (fun i j => (a i * b j - a j * b i) ^ 2) N (fun i j => sq _)
    omega
  have hA : 0 ≤ sum1 (fun i => a i ^ 2) N := hs _ N (fun k _ _ => sq _)
  have hB : 0 ≤ sum1 (fun i => b i ^ 2) N := hs _ N (fun k _ _ => sq _)
  have exq : ∀ n, sum1 (fun i => (a i + b i) ^ 2) n = sum1 (fun i => a i ^ 2) n + sum1 (fun i => b i ^ 2) n + 2 * sum1 (fun i => a i * b i) n := by
    intro n
    induction n with
    | zero => simp [sum1]
    | succ n ih =>
      simp only [sum1]
      rw [ih]
      grind
  have hex := exq N
  intro Qa Qb Qab Bab
  simp only [Qa, Qb, Qab, Bab]
  rw [hex]
  generalize sum1 (fun i => a i ^ 2) N = A at *
  generalize sum1 (fun i => b i ^ 2) N = B at *
  generalize sum1 (fun i => a i * b i) N = C at *
  have acz : (a₀ ^ 2 - A) * (b₀ ^ 2 - B) ≤ (a₀ * b₀ - C) ^ 2 := by
    have idt : A * ((a₀ * b₀ - C) ^ 2 - (a₀ ^ 2 - A) * (b₀ ^ 2 - B))
        = (b₀ * A - a₀ * C) ^ 2 + (a₀ ^ 2 - A) * (A * B - C ^ 2) := by grind
    have t1 := sq (b₀ * A - a₀ * C)
    have t2 := Int.mul_nonneg (by omega : (0:Int) ≤ a₀ ^ 2 - A) (by omega : (0:Int) ≤ A * B - C ^ 2)
    rcases Int.lt_or_eq_of_le hA with hpos | hzero
    · have hX : 0 ≤ (a₀ * b₀ - C) ^ 2 - (a₀ ^ 2 - A) * (b₀ ^ 2 - B) := by
        rcases Int.lt_or_le ((a₀ * b₀ - C) ^ 2 - (a₀ ^ 2 - A) * (b₀ ^ 2 - B)) 0 with hn | hn
        · have := Int.mul_neg_of_pos_of_neg hpos hn
          omega
        · exact hn
      omega
    · subst hzero
      have hC2 : C ^ 2 = 0 := by
        have := sq C
        have e : 0 * B = 0 := Int.zero_mul B
        omega
      have hC := sqz C hC2
      subst hC
      have e : (a₀ * b₀ - 0) ^ 2 - (a₀ ^ 2 - 0) * (b₀ ^ 2 - B) = a₀ ^ 2 * B := by grind
      have := Int.mul_nonneg (sq a₀) hB
      omega
  have m1 : A * B ≤ a₀ ^ 2 * B := Int.mul_le_mul_of_nonneg_right ha_cone hB
  have m2 : a₀ ^ 2 * B ≤ a₀ ^ 2 * b₀ ^ 2 := Int.mul_le_mul_of_nonneg_left hb_cone (sq a₀)
  have e : a₀ ^ 2 * b₀ ^ 2 = (a₀ * b₀) ^ 2 := by grind
  have hP0 : 0 ≤ a₀ * b₀ := Int.mul_nonneg ha0 hb0
  have hC : C ≤ a₀ * b₀ := by
    rcases Int.lt_or_le (a₀ * b₀) C with hc | hc
    · have h1 := Int.mul_pos (by omega : (0:Int) < C - a₀ * b₀) (by omega : (0:Int) < C + a₀ * b₀)
      have e2 : (C - a₀ * b₀) * (C + a₀ * b₀) = C ^ 2 - (a₀ * b₀) ^ 2 := by grind
      omega
    · exact hc
  have d1 : (a₀ + b₀) ^ 2 - (A + B + 2 * C) - (a₀ ^ 2 - A) - (b₀ ^ 2 - B) = 2 * (a₀ * b₀ - C) := by grind
  refine ⟨d1, by omega, ?_⟩
  rw [d1]
  have e3 : (2 * (a₀ * b₀ - C)) ^ 2 = 4 * (a₀ * b₀ - C) ^ 2 := by grind
  have e4 : 4 * (a₀ ^ 2 - A) * (b₀ ^ 2 - B) = 4 * ((a₀ ^ 2 - A) * (b₀ ^ 2 - B)) := by grind
  omega
