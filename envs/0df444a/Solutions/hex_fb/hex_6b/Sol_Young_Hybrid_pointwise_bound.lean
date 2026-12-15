-- Prove2me | solution 1 for Young.Hybrid.pointwise_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:35.12565+00:00
-- url     : https://prove2.me/submissions/e4087478-cbce-4642-b317-fb9ab684e2af

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Theorems.hex_de.hex_6d.Thm_Young_Hybrid_famSum_add
import Theorems.hex_eb.hex_15.Thm_Young_Hybrid_famSum_const_mul
import Theorems.hex_15.hex_32.Thm_Young_Hybrid_famSum_mono
import Theorems.hex_a7.hex_ee.Thm_Young_Hybrid_largeSieve_family_interval
import Theorems.hex_27.hex_57.Thm_Young_Hybrid_norm_add_sq_le_prime
import Mathlib

/-!
# The hybrid large sieve for the family `χθ`

`∫_{−T}^{T} ∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n ≤ N} c_n χθ(n) n^{it}|² dt
   ≪ (1 + log T) (Q²kT + N) ∑ |c_n|²`

(`hybridLargeSieve`). The proof: the Gaussian form of Gallagher's lemma (`kernel_identity`) turns the
`t`-integral into an `x`-integral of sums `∑_n c_n χθ(n) e^{−a(x − log n)²}`; for each `x` the terms
with `|x − log n| ≤ h` lie in an interval of length `≪ hN` and get the large sieve for the family
(`largeSieve_family`) with that length, and the others are damped by `e^{−a h²}`.
-/

open Finset ElliottHalberstam MeasureTheory

namespace Young.Hybrid

/-! ### Sums over the family -/



variable {Q k : ℕ}













/-! ### The large sieve for coefficients supported in an interval -/



/-! ### The pointwise bound in `x` -/



theorem gw_pos (a x : ℝ) (n : ℕ) : 0 < gw a x n := Real.exp_pos _



theorem gw_sq_le_of_far {a h x : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : ¬ |x - Real.log n| ≤ h)
    (hh : 0 ≤ h) : gw a x n ^ 2 ≤ Real.exp (-a * h ^ 2) * gw a x n := by
  unfold gw
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have : h ^ 2 ≤ (x - Real.log n) ^ 2 := by
    rw [← sq_abs (x - Real.log n)]; exact pow_le_pow_left₀ hh (not_le.1 hn).le 2
  nlinarith





/-! ### Integrating over `x` -/

















/-! ### The hybrid large sieve -/



end Young.Hybrid



open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

/-- For each `x`, the family sum of `|∑_n c_n χθ(n) e^{−a(x − log n)²}|²` is at most
`∑_n |c_n|² (A w_n² + B e^{−a h²} w_n)`, `w_n = e^{−a(x − log n)²}`, with
`A = 2(4(N(e^{2h} − 1) + 1) + 5Q²k + 4)` (terms with `|x − log n| ≤ h`, an interval of length
`≤ N(e^{2h} − 1) + 1`) and `B = 2(4N + 5Q²k + 4)` (the others). -/
theorem solution (hQ : 1 ≤ Q) (hk : 1 ≤ k) (N : ℕ) (c : ℕ → ℂ) {a h : ℝ} (ha : 0 ≤ a)
    (hh : 0 ≤ h) (x : ℝ) :
    famSum Q k (fun q χ θ ↦ ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ)‖ ^ 2) ≤
      ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 *
        (2 * (4 * (N * (Real.exp (2 * h) - 1) + 1) + 5 * ((Q : ℝ) ^ 2 * k) + 4) * gw a x n ^ 2 +
          2 * (4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4) * Real.exp (-a * h ^ 2) * gw a x n) := by
  classical
  set near := (Icc 1 N).filter (fun n : ℕ ↦ |x - Real.log n| ≤ h) with hnear
  set far := (Icc 1 N).filter (fun n : ℕ ↦ ¬ |x - Real.log n| ≤ h) with hfar
  set b : ℕ → ℂ := fun n ↦ c n * (gw a x n : ℂ) with hb
  have hsplit : ∀ q (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k),
      ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ)‖ ^ 2 ≤
        2 * ‖∑ n ∈ near, b n * χ n * θ n‖ ^ 2 + 2 * ‖∑ n ∈ far, b n * χ n * θ n‖ ^ 2 := by
    intro q χ θ
    have : ∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ) =
        ∑ n ∈ near, b n * χ n * θ n + ∑ n ∈ far, b n * χ n * θ n := by
      rw [hnear, hfar, sum_filter_add_sum_filter_not]
      refine sum_congr rfl fun n _ ↦ ?_
      simp only [hb]; ring
    rw [this]; exact norm_add_sq_le_prime _ _
  -- the near terms lie in an interval of length `⌊N(e^{2h} − 1)⌋ + 1`
  set M : ℕ := ⌈Real.exp (x - h)⌉₊ with hM
  set L : ℕ := ⌊(N : ℝ) * (Real.exp (2 * h) - 1)⌋₊ + 1 with hL
  have hE : 0 ≤ Real.exp (2 * h) - 1 := by
    have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * h); linarith
  have hnearI : ∀ n ∈ near, M ≤ n ∧ n < M + L := by
    intro n hn
    rw [hnear, mem_filter, mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hx⟩ := hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [abs_le] at hx
    have hlo : Real.exp (x - h) ≤ n := by
      rw [← Real.exp_log hn0]; exact Real.exp_le_exp.2 (by linarith)
    have hhi : (n : ℝ) ≤ Real.exp (x + h) := by
      rw [← Real.exp_log hn0]; exact Real.exp_le_exp.2 (by linarith)
    have hMn : M ≤ n := Nat.ceil_le.2 hlo
    refine ⟨hMn, ?_⟩
    have hMr : Real.exp (x - h) ≤ M := Nat.le_ceil _
    have key : ((n - M : ℕ) : ℝ) ≤ (N : ℝ) * (Real.exp (2 * h) - 1) := by
      rw [Nat.cast_sub hMn]
      have e1 : Real.exp (x + h) = Real.exp (x - h) * Real.exp (2 * h) := by
        rw [← Real.exp_add]; ring_nf
      have hNr : (n : ℝ) ≤ N := by exact_mod_cast hnN
      calc (n : ℝ) - M ≤ Real.exp (x + h) - Real.exp (x - h) := by linarith
        _ = Real.exp (x - h) * (Real.exp (2 * h) - 1) := by rw [e1]; ring
        _ ≤ n * (Real.exp (2 * h) - 1) := mul_le_mul_of_nonneg_right hlo hE
        _ ≤ N * (Real.exp (2 * h) - 1) := mul_le_mul_of_nonneg_right hNr hE
    have := Nat.le_floor key
    omega
  have hfarI : ∀ n ∈ far, 1 ≤ n ∧ n < 1 + N := by
    intro n hn
    rw [hfar, mem_filter, mem_Icc] at hn
    omega
  have hnearS := largeSieve_family_interval hQ hk M L near hnearI b
  have hfarS := largeSieve_family_interval hQ hk 1 N far hfarI b
  have hLr : (L : ℝ) ≤ N * (Real.exp (2 * h) - 1) + 1 := by
    rw [hL]; push_cast
    have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hE)
    linarith
  have hnb : ∑ n ∈ near, ‖b n‖ ^ 2 ≤ ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * gw a x n ^ 2 := by
    calc ∑ n ∈ near, ‖b n‖ ^ 2 = ∑ n ∈ near, ‖c n‖ ^ 2 * gw a x n ^ 2 := by
          refine sum_congr rfl fun n _ ↦ ?_
          simp only [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (gw_pos a x n)]; ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
  have hfb : ∑ n ∈ far, ‖b n‖ ^ 2 ≤
      ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * (Real.exp (-a * h ^ 2) * gw a x n) := by
    calc ∑ n ∈ far, ‖b n‖ ^ 2 ≤ ∑ n ∈ far, ‖c n‖ ^ 2 * (Real.exp (-a * h ^ 2) * gw a x n) := by
          refine sum_le_sum fun n hn ↦ ?_
          have hfn := (mem_filter.1 hn).2
          simp only [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (gw_pos a x n), mul_pow]
          exact mul_le_mul_of_nonneg_left (gw_sq_le_of_far ha hfn hh) (by positivity)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ ↦
          mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (gw_pos a x n).le)
  have hA0 : (0 : ℝ) ≤ 4 * L + 5 * ((Q : ℝ) ^ 2 * k) + 4 := by positivity
  have hB0 : (0 : ℝ) ≤ 4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4 := by positivity
  calc famSum Q k (fun q χ θ ↦ ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ)‖ ^ 2)
      ≤ famSum Q k (fun q χ θ ↦ 2 * ‖∑ n ∈ near, b n * χ n * θ n‖ ^ 2 +
          2 * ‖∑ n ∈ far, b n * χ n * θ n‖ ^ 2) := famSum_mono hsplit
    _ = 2 * famSum Q k (fun q χ θ ↦ ‖∑ n ∈ near, b n * χ n * θ n‖ ^ 2) +
          2 * famSum Q k (fun q χ θ ↦ ‖∑ n ∈ far, b n * χ n * θ n‖ ^ 2) := by
        rw [famSum_add, famSum_const_mul, famSum_const_mul]
    _ ≤ 2 * ((4 * L + 5 * ((Q : ℝ) ^ 2 * k) + 4) * ∑ n ∈ near, ‖b n‖ ^ 2) +
          2 * ((4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4) * ∑ n ∈ far, ‖b n‖ ^ 2) := by
        gcongr
    _ ≤ 2 * ((4 * (N * (Real.exp (2 * h) - 1) + 1) + 5 * ((Q : ℝ) ^ 2 * k) + 4) *
            ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * gw a x n ^ 2) +
          2 * ((4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4) *
            ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * (Real.exp (-a * h ^ 2) * gw a x n)) := by
        gcongr
    _ = _ := by
        rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun n _ ↦ ?_
        ring
