-- Prove2me | solution 1 for LefebvreVariations.multibrot_inradius
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T19:29:18.048792+00:00
-- url     : https://prove2.me/submissions/60e2916f-8c6f-40da-afbb-451f064a4afa

import Mathlib
import Definitions.hex_8f.hex_17.Def_mandelbrot_sets

set_option autoImplicit false

open Topology Set Function Filter Bornology Metric

namespace MultiAux

/-- The real orbit of `0` under `x ↦ xⁿ + c`. -/
def orb (n : ℕ) (c : ℝ) (k : ℕ) : ℝ := (fun x : ℝ => x ^ n + c)^[k] 0

theorem orb_zero (n : ℕ) (c : ℝ) : orb n c 0 = 0 := rfl

theorem orb_succ (n : ℕ) (c : ℝ) (k : ℕ) : orb n c (k + 1) = orb n c k ^ n + c := by
  unfold orb
  rw [Function.iterate_succ_apply']

theorem complex_orb (n : ℕ) (c : ℝ) (k : ℕ) :
    (fun z : ℂ => z ^ n + (c : ℂ))^[k] 0 = ((orb n c k : ℝ) : ℂ) := by
  induction k with
  | zero => simp [orb]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, orb_succ]
    push_cast
    rfl

/-- Membership in the Multibrot set for a real parameter, in terms of the real orbit. -/
theorem mem_iff (n : ℕ) (c : ℝ) :
    (c : ℂ) ∈ Mandelbrot.multibrotSet n ↔ ¬ Tendsto (fun k => |orb n c k|) atTop atTop := by
  show ¬ Tendsto (fun k ↦ (fun z : ℂ ↦ z ^ n + (c : ℂ))^[k] 0) atTop (cobounded ℂ) ↔ _
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h : (fun k => ‖(fun z : ℂ ↦ z ^ n + (c : ℂ))^[k] 0‖) = fun k => |orb n c k| := by
    funext k
    rw [complex_orb, Complex.norm_real, Real.norm_eq_abs]
  rw [h]

/-- The interval `[-p, p]` is invariant when `|c| ≤ p - pⁿ`. -/
theorem bounded_of_abs_le (n : ℕ) {p c : ℝ} (hp : 0 ≤ p) (hc : |c| ≤ p - p ^ n) :
    ∀ k, |orb n c k| ≤ p := by
  intro k
  induction k with
  | zero =>
    rw [orb_zero, abs_zero]
    exact hp
  | succ k ih =>
    rw [orb_succ]
    calc |orb n c k ^ n + c| ≤ |orb n c k ^ n| + |c| := abs_add_le _ _
      _ = |orb n c k| ^ n + |c| := by rw [abs_pow]
      _ ≤ p ^ n + (p - p ^ n) := add_le_add (pow_le_pow_left₀ (abs_nonneg _) ih n) hc
      _ = p := by ring

/-- Above the maximum of `x - xⁿ` on `[0, ∞)` the orbit grows linearly. -/
theorem escape_of_gt (n : ℕ) {M c : ℝ} (htan : ∀ x : ℝ, 0 ≤ x → x - x ^ n ≤ M) (h : M < c) :
    Tendsto (fun k => |orb n c k|) atTop atTop := by
  have hδ : 0 < c - M := by linarith
  have key : ∀ k : ℕ, (k : ℝ) * (c - M) ≤ orb n c k := by
    intro k
    induction k with
    | zero => simp [orb_zero]
    | succ k ih =>
      rw [orb_succ]
      push_cast
      have hx : 0 ≤ orb n c k := le_trans (by positivity) ih
      have := htan (orb n c k) hx
      linarith
  have ht : Tendsto (fun k => orb n c k) atTop atTop :=
    tendsto_atTop_mono key (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  exact tendsto_abs_atTop_atTop.comp ht

/-- Odd symmetry of the orbit. -/
theorem orb_neg {n : ℕ} (hodd : Odd n) (c : ℝ) (k : ℕ) : orb n (-c) k = -orb n c k := by
  induction k with
  | zero => simp [orb_zero]
  | succ k ih =>
    rw [orb_succ, orb_succ, ih, hodd.neg_pow]
    ring

/-- The real slice for odd `n`, given the tangency point `p`. -/
theorem main {n : ℕ} (hodd : Odd n) {p M : ℝ} (hp : 0 ≤ p)
    (htan : ∀ x : ℝ, 0 ≤ x → x - x ^ n ≤ p - p ^ n) (hM : M = p - p ^ n) :
    {x : ℝ | (x : ℂ) ∈ Mandelbrot.multibrotSet n} = Set.Icc (-M) M := by
  subst hM
  ext c
  rw [Set.mem_ofPred_eq, mem_iff, Set.mem_Icc]
  constructor
  · intro h
    by_contra hcon
    rw [not_and_or, not_le, not_le] at hcon
    rcases hcon with hlt | hgt
    · apply h
      have h' := escape_of_gt n htan (c := -c) (by linarith)
      have e : (fun k => |orb n (-c) k|) = fun k => |orb n c k| := by
        funext k
        rw [orb_neg hodd, abs_neg]
      rwa [e] at h'
    · exact h (escape_of_gt n htan hgt)
  · rintro ⟨h1, h2⟩ ht
    obtain ⟨k, hk⟩ := (ht.eventually (eventually_ge_atTop (p + 1))).exists
    have := bounded_of_abs_le n hp (abs_le.2 ⟨h1, h2⟩) k
    linarith

/-- The closed disc of radius `p` is invariant when `‖c‖ ≤ p - pⁿ`. -/
theorem cbounded (n : ℕ) {p : ℝ} {c : ℂ} (hp : 0 ≤ p) (hc : ‖c‖ ≤ p - p ^ n) :
    ∀ k, ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ ≤ p := by
  intro k
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc ‖((fun z : ℂ => z ^ n + c)^[k] 0) ^ n + c‖
        ≤ ‖((fun z : ℂ => z ^ n + c)^[k] 0) ^ n‖ + ‖c‖ := norm_add_le _ _
      _ = ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ ^ n + ‖c‖ := by rw [norm_pow]
      _ ≤ p ^ n + (p - p ^ n) := add_le_add (pow_le_pow_left₀ (norm_nonneg _) ih n) hc
      _ = p := by ring

/-- The tangent inequality at the point `p` with `(m + 1) pᵐ = 1`, from Bernoulli's inequality. -/
theorem tangent (m : ℕ) {p : ℝ} (hp : 0 < p) (hnp : ((m : ℝ) + 1) * p ^ m = 1) (x : ℝ)
    (hx : 0 ≤ x) : x - x ^ (m + 1) ≤ p - p ^ (m + 1) := by
  have hxp : 0 ≤ x / p := div_nonneg hx hp.le
  have B := one_add_mul_le_pow (a := x / p - 1) (by linarith) (m + 1)
  rw [add_sub_cancel] at B
  have h1 : (x / p) ^ (m + 1) * p ^ (m + 1) = x ^ (m + 1) := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')]
  have h2 := mul_le_mul_of_nonneg_right B (pow_pos hp (m + 1)).le
  rw [h1] at h2
  have e0 : (x / p - 1) * p = x - p := by
    field_simp
  have e : (1 + ((m + 1 : ℕ) : ℝ) * (x / p - 1)) * p ^ (m + 1) = p ^ (m + 1) + (x - p) := by
    rw [pow_succ]
    push_cast
    linear_combination ((m : ℝ) + 1) * p ^ m * e0 + (x - p) * hnp
  rw [e] at h2
  linarith

end MultiAux

open MultiAux in
theorem solution (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 0 ≤ r) :
    Metric.closedBall (0 : ℂ) r ⊆ Mandelbrot.multibrotSet n ↔
      r ≤ ((n : ℝ) - 1) / (n : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hN : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  -- `q = (m+1)^(1/m)` and the tangency point `p = 1/q`
  set q : ℝ := ((m : ℝ) + 1) ^ (1 / (m : ℝ)) with hqdef
  have hq0 : 0 < q := Real.rpow_pos_of_pos hN _
  have hqm : q ^ m = (m : ℝ) + 1 := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul hN.le,
      show 1 / (m : ℝ) * (m : ℝ) = 1 by field_simp, Real.rpow_one]
  have hp : (0 : ℝ) < 1 / q := by positivity
  have hnp : ((m : ℝ) + 1) * (1 / q) ^ m = 1 := by
    rw [div_pow, one_pow, hqm]
    field_simp
  have hR : (((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1))
      = 1 / q - (1 / q) ^ (m + 1) := by
    push_cast
    rw [add_sub_cancel_right, show ((m : ℝ) + 1) / (m : ℝ) = 1 + 1 / (m : ℝ) by field_simp,
      Real.rpow_add hN, Real.rpow_one, ← hqdef]
    have e : (1 / q) ^ (m + 1) = 1 / (((m : ℝ) + 1) * q) := by
      rw [div_pow, one_pow, pow_succ, hqm]
    rw [e]
    field_simp
    ring
  rw [hR]
  constructor
  · intro hsub
    by_contra hlt
    rw [not_le] at hlt
    have hmem : ((r : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    have h := hsub hmem
    rw [mem_iff] at h
    exact h (escape_of_gt (m + 1) (tangent m hp hnp) hlt)
  · intro hle c hc
    rw [mem_closedBall_zero_iff] at hc
    show ¬ Tendsto (fun k ↦ (fun z : ℂ ↦ z ^ (m + 1) + c)^[k] 0) atTop (cobounded ℂ)
    rw [← tendsto_norm_atTop_iff_cobounded]
    intro ht
    obtain ⟨k, hk⟩ := (ht.eventually (eventually_ge_atTop (1 / q + 1))).exists
    have := cbounded (m + 1) hp.le (hc.trans hle) k
    linarith


