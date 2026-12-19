-- Prove2me | solution 1 for erdos243_prefix_lcm_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T13:24:20.802197+00:00
-- url     : https://prove2.me/submissions/261fe18b-143a-4f7f-b923-31e4a0438fed

import Mathlib

open Filter Finset
open scoped Topology

theorem solution
    (h₁ : ∀ (a : ℕ → ℕ) (S : ℚ), StrictMono a →
      (∀ᶠ n in atTop, 3 * a n ^ 2 ≤ 4 * a (n + 1) ∧ 4 * a (n + 1) ≤ 5 * a n ^ 2) →
      HasSum (fun i ↦ (1 : ℚ) / a i) S →
      ∀ᶠ n in atTop,
        let R := S - ∑ i ∈ range n, (1 : ℚ) / a i
        0 < R ∧ (a n : ℚ) * R ≤ 2 ∧ 2 * |((a n : ℚ) - 1) * R - 1| < R)
    (h₂ : ∀ (a : ℕ → ℕ), StrictMono a →
      Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1) →
      (∃ K : ℕ, ∀ᶠ n in atTop,
        let L := (range n).lcm (fun i ↦ max (a i) 1)
        (a n : ℚ) ^ 3 ≤ K * (L : ℚ) * |(a n : ℚ) ^ 2 - a n + 1 - a (n + 1)|) →
      ¬ Summable (fun i ↦ (1 : ℚ) / a i)) :
    ∀ (a : ℕ → ℕ), StrictMono a →
      Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1) →
      Summable ((1 : ℚ) / a ·) →
        ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  have growth : ∀ {a : ℕ → ℕ}, StrictMono a →
      Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1) →
      ∀ᶠ n in atTop, 3 * a n ^ 2 ≤ 4 * a (n + 1) ∧ 4 * a (n + 1) ≤ 5 * a n ^ 2 := by
    intro a ha hl
    have h : Tendsto (fun n ↦ (a (n + 1) : ℝ) / (a n : ℝ) ^ 2) atTop (𝓝 1) := by
      simpa [Function.comp_def] using hl.comp (tendsto_add_atTop_nat 1)
    filter_upwards [h.eventually_const_lt (show (3 : ℝ) / 4 < 1 by norm_num),
      h.eventually_lt_const (show (1 : ℝ) < 5 / 4 by norm_num), eventually_ge_atTop 1]
      with n h₁ h₂ hn
    have hp : 0 < a n := hn.trans (ha.id_le n)
    have hsq : 0 < (a n : ℝ) ^ 2 := by positivity
    have l := (lt_div_iff₀ hsq).mp h₁
    have u := (div_lt_iff₀ hsq).mp h₂
    exact_mod_cast (show 3 * (a n : ℝ) ^ 2 ≤ 4 * a (n+1) ∧
      4 * (a (n+1) : ℝ) ≤ 5 * a n ^ 2 from ⟨by linarith, by linarith⟩)
  have small_lcm : ∀ {a : ℕ → ℕ}, StrictMono a →
      (∀ᶠ n in atTop, 3 * a n ^ 2 ≤ 4 * a (n + 1) ∧ 4 * a (n + 1) ≤ 5 * a n ^ 2) →
      ∀ (q : ℕ), ∀ᶠ n in atTop, 8 * q * (range n).lcm (fun i ↦ max (a i) 1) < a n ^ 3 := by
    intro a ha hg q
    let L := fun n ↦ (range n).lcm (fun i ↦ max (a i) 1)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.and (eventually_ge_atTop 4))
    let C := 8 * q * L N
    have bound (n : ℕ) (hn : N ≤ n) : 8 * q * L n ≤ C * a n ^ 2 := by
      induction n, hn using Nat.le_induction with
      | base =>
        have hx : 4 ≤ a N := (hN N le_rfl).2.trans (ha.id_le N)
        exact Nat.le_mul_of_pos_right C (by positivity)
      | succ n hn ih =>
        have hx : 4 ≤ a n := (hN n hn).2.trans (ha.id_le n)
        have hy : a n ^ 2 ≤ 2 * a (n+1) := by have := (hN n hn).1.1; omega
        have hstep : a n ^ 2 * a n ≤ a (n+1) ^ 2 := by
          apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
          calc
            _ ≤ a n * (a n ^ 2 * a n) := Nat.mul_le_mul_right _ hx
            _ = (a n ^ 2) ^ 2 := by ring
            _ ≤ (2 * a (n+1)) ^ 2 := Nat.pow_le_pow_left hy _
            _ = _ := by ring
        have hl : L (n+1) ≤ a n * L n := by
          unfold L
          rw [range_add_one, lcm_insert, max_eq_left (by omega : 1 ≤ a n)]
          exact Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero
            (lcm_ne_zero_iff.mpr (by intros; omega)))) (Nat.lcm_dvd_mul _ _)
        calc
          _ ≤ 8 * q * (a n * L n) := Nat.mul_le_mul_left _ hl
          _ = 8 * q * L n * a n := by ring
          _ ≤ C * a n ^ 2 * a n := Nat.mul_le_mul_right _ ih
          _ = C * (a n ^ 2 * a n) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hstep
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop C] with n hn hc
    have hx := hc.trans_le (ha.id_le n)
    exact (bound n hn).trans_lt (by
      rw [show a n ^ 3 = a n * a n ^ 2 by ring]
      exact Nat.mul_lt_mul_of_pos_right hx (pow_pos (by omega) _))
  have cleared : ∀ (a : ℕ → ℕ) (S : ℚ) (n : ℕ),
      let L := (range n).lcm (fun i ↦ max (a i) 1)
      let R := S - ∑ i ∈ range n, (1 : ℚ) / a i
      ∃ z : ℤ, (S.den : ℚ) * L * (((a n : ℚ) - 1) * R - 1) = z := by
    intro a S n
    let L := (range n).lcm (fun i ↦ max (a i) 1)
    have hi (i : ℕ) (hi : i ∈ range n) : ∃ t : ℤ, (L : ℚ) * (1 / a i) = t := by
      by_cases hz : a i = 0
      · exact ⟨0, by simp [hz]⟩
      have hd : max (a i) 1 ∣ L := dvd_lcm hi
      rw [max_eq_left (by omega : 1 ≤ a i)] at hd
      obtain ⟨t, ht⟩ := hd
      refine ⟨t, ?_⟩
      rw [ht]
      push_cast
      have hne : (a i : ℚ) ≠ 0 := by exact_mod_cast hz
      field_simp
    choose! t ht using hi
    have hs : (L : ℚ) * (∑ i ∈ range n, (1 : ℚ) / a i) = ((∑ i ∈ range n, t i : ℤ) : ℚ) := by
      rw [mul_sum, Int.cast_sum]
      exact sum_congr rfl ht
    refine ⟨((a n : ℤ) - 1) * (L * S.num - S.den * ∑ i ∈ range n, t i) - S.den * L, ?_⟩
    change (S.den : ℚ) * L * (((a n : ℚ) - 1) * (S - ∑ i ∈ range n, (1 : ℚ) / a i) - 1) = _
    rw [Int.cast_sub, Int.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_sub,
      Int.cast_mul, Int.cast_mul, ← hs, ← S.den_mul_eq_num]
    push_cast
    ring
  have transport : ∀ {x y R T : ℚ}, 0 < x → R = 1 / x + T →
      x * ((x - 1) * R - 1) = (x ^ 2 - x + 1 - y) * T + ((y - 1) * T - 1) := by
    intro x y R T hx hr
    rw [hr]; field_simp; ring
  have next_hit : ∀ {x y : ℕ} {R T : ℚ}, 0 < (x : ℚ) → R = 1 / (x : ℚ) + T →
      0 < T → 2 * |((y : ℚ) - 1) * T - 1| < T → ((x : ℚ) - 1) * R = 1 →
      ((y : ℚ) - 1) * T = 1 ∧ y = x ^ 2 - x + 1 := by
    intro x y R T hx hr ht hb hz
    have h := transport (y := (y : ℚ)) hx hr
    rw [hz, sub_self, mul_zero] at h
    have he : ((x : ℚ) ^ 2 - x + 1 - y) * T = -(((y : ℚ) - 1) * T - 1) := by linarith
    have hd : (x : ℚ) ^ 2 - x + 1 - y = 0 := by
      by_contra hne
      have hne' : (x : ℤ) ^ 2 - x + 1 - y ≠ 0 := by exact_mod_cast hne
      have hle : (1 : ℚ) ≤ |(x : ℚ) ^ 2 - x + 1 - y| := by
        exact_mod_cast Int.one_le_abs hne'
      have hm := mul_le_mul_of_nonneg_right hle ht.le
      rw [one_mul, ← abs_of_pos ht] at hm
      rw [← abs_mul, he, abs_neg, abs_of_pos ht] at hm
      linarith
    rw [hd, zero_mul] at he
    have heq : x ^ 2 + 1 = x + y := by
      exact_mod_cast (show (x : ℚ) ^ 2 + 1 = x + y by linarith)
    have hx' : 0 < x := by exact_mod_cast hx
    have hle : x ≤ x ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hx'
    exact ⟨by linarith, by omega⟩
  have large_defect : ∀ {x y R T m : ℚ}, 0 < x → x ^ 2 ≤ 2 * y →
      R = 1 / x + T → 0 < T → y * T ≤ 2 → 2 * |(y - 1) * T - 1| < T →
      0 < m → 8 * m < x ^ 3 → 1 ≤ |m * ((x - 1) * R - 1)| →
      x ^ 3 ≤ 8 * m * |x ^ 2 - x + 1 - y| := by
    intro x y R T m hx hg hr ht hu hb hm hs hz
    let D := |x ^ 2 - x + 1 - y|
    have hxt : x ^ 2 * T ≤ 4 := by linarith [mul_le_mul_of_nonneg_right hg ht.le]
    have hle : x ≤ m * ((D + 1) * T) := by
      calc
        x ≤ x * |m * ((x - 1) * R - 1)| := le_mul_of_one_le_right hx.le hz
        _ = m * |x * ((x - 1) * R - 1)| := by
          rw [abs_mul, abs_mul, abs_of_pos hm, abs_of_pos hx]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hm.le
          rw [transport (y := y) hx hr]
          apply (abs_add_le _ _).trans
          rw [abs_mul, abs_of_pos ht]
          unfold D; linarith
    have hbound : x ^ 3 ≤ 4 * m * (D + 1) := by
      calc
        x ^ 3 = x * x ^ 2 := by ring
        _ ≤ m * ((D + 1) * T) * x ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = m * (D + 1) * (x ^ 2 * T) := by ring
        _ ≤ m * (D + 1) * 4 := mul_le_mul_of_nonneg_left hxt (by unfold D; positivity)
        _ = _ := by ring
    change x ^ 3 ≤ 8 * m * D
    linarith
  intro a ha hl hsum
  obtain ⟨S, hS⟩ := hsum
  let R (n : ℕ) := S - ∑ i ∈ range n, (1 : ℚ) / a i
  have step (n : ℕ) : R n = 1 / (a n : ℚ) + R (n+1) := by
    simp only [R, sum_range_succ]; ring
  have hg := growth ha hl
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((h₁ a S ha hg hS).and (eventually_ge_atTop 1))
  have pos (n : ℕ) (hn : N ≤ n) : 0 < (a n : ℚ) := by
    exact_mod_cast (show 0 < a n from (hN n hn).2.trans (ha.id_le n))
  by_cases hit : ∃ n ≥ N, ((a n : ℚ) - 1) * R n = 1
  · obtain ⟨j, hj, hz⟩ := hit
    have advance (n : ℕ) (hn : j ≤ n) (he : ((a n : ℚ) - 1) * R n = 1) :
        ((a (n+1) : ℚ) - 1) * R (n+1) = 1 ∧ a (n+1) = a n ^ 2 - a n + 1 := by
      obtain ⟨ht, _, hb⟩ := (hN (n+1) (by omega)).1
      exact next_hit (pos n (hj.trans hn)) (step n) ht hb he
    have hits (n : ℕ) (hn : j ≤ n) : ((a n : ℚ) - 1) * R n = 1 := by
      induction n, hn using Nat.le_induction with
      | base => exact hz
      | succ n hn ih => exact (advance n hn ih).1
    filter_upwards [eventually_ge_atTop (j+1)] with n hn
    have hk : j ≤ n - 1 := by omega
    have he := (advance (n-1) hk (hits _ hk)).2
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at he
  · exfalso
    apply h₂ a ha hl ⟨8 * S.den, ?_⟩ ⟨S, hS⟩
    filter_upwards [eventually_ge_atTop N, small_lcm ha hg S.den, hg] with n hn hs hband
    let L := (range n).lcm (fun i ↦ max (a i) 1)
    have hL : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (by intros; omega))
    let m := (S.den : ℚ) * L
    have hm : 0 < m := by have := S.den_pos; unfold m; positivity
    obtain ⟨z, hz⟩ := cleared a S n
    change m * (((a n : ℚ) - 1) * R n - 1) = (z : ℚ) at hz
    have hnz : z ≠ 0 := by
      intro hzero
      rw [hzero, Int.cast_zero] at hz
      exact hit ⟨n, hn, sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hm.ne')⟩
    have hone : 1 ≤ |m * (((a n : ℚ) - 1) * R n - 1)| := by
      rw [hz]; exact_mod_cast Int.one_le_abs hnz
    have hsmall : 8 * m < (a n : ℚ) ^ 3 := by
      unfold m; rw [← mul_assoc]; exact_mod_cast hs
    have hlow : (a n : ℚ) ^ 2 ≤ 2 * a (n+1) := by
      exact_mod_cast (show a n ^ 2 ≤ 2 * a (n+1) by omega)
    obtain ⟨ht, hu, hb⟩ := (hN (n+1) (by omega)).1
    change (a n : ℚ) ^ 3 ≤ ((8 * S.den : ℕ) : ℚ) * L * |(a n : ℚ) ^ 2 - a n + 1 - a (n+1)|
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc 8]
    exact large_defect (pos n hn) hlow (step n) ht hu hb hm hsmall hone
