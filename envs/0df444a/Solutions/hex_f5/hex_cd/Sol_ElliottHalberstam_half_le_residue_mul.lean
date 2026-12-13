-- Prove2me | solution 1 for ElliottHalberstam.half_le_residue_mul
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:17:28.199332+00:00
-- url     : https://prove2.me/submissions/af8f973c-f453-490f-9f5a-8f22704a69a8

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds
import Theorems.hex_09.hex_6d.Thm_ElliottHalberstam_re_LSeries_logMul_two

section
open Finset LSeries Filter Topology Nat

namespace ElliottHalberstam

/-- The iterated derivatives of `λ/(s − 1)` at `s = 2`. -/
theorem iteratedDeriv_div_sub_one (lam : ℂ) (n : ℕ) :
    iteratedDeriv n (fun s : ℂ ↦ lam / (s - 1)) 2 = lam * ((-1) ^ n * n !) := by
  have h1 : (fun s : ℂ ↦ lam / (s - 1)) = fun s ↦ lam * (fun z : ℂ ↦ Inv.inv (z - 1)) s := by
    funext s; rw [div_eq_mul_inv]
  rw [h1, iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const n Inv.inv (1 : ℂ),
    iteratedDeriv_eq_iterate]
  simp only [iter_deriv_inv]
  norm_num

end ElliottHalberstam
end

open Finset LSeries Filter Topology Nat
open ElliottHalberstam
theorem solution {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1)
    (habs : abscissaOfAbsConv (fun n ↦ (a n : ℂ)) ≤ 1)
    {H : ℂ → ℂ} (hH : Differentiable ℂ H) {lam : ℝ} (hlam : 0 ≤ lam)
    (hFH : ∀ s : ℂ, 1 < s.re → LSeries (fun n ↦ (a n : ℂ)) s = H s + lam / (s - 1))
    {B : ℝ} (hB : ∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖H s‖ ≤ B)
    {β : ℝ} (hβ : 7 / 8 ≤ β) (hβ1 : β < 1) (hneg : (H β).re ≤ lam / (1 - β))
    {M : ℕ} (hM : 1 ≤ M) (hBM : 4 * B * (3 / 4 : ℝ) ^ M ≤ 1 / 2) :
    1 / 2 ≤ lam * (1 / (1 - β) + M * (2 - β) ^ M) := by
  set f : ℕ → ℂ := fun n ↦ (a n : ℂ) with hf
  set t : ℝ := 2 - β with ht
  have ht1 : 1 ≤ t := by rw [ht]; linarith
  have ht2 : t ≤ 9 / 8 := by rw [ht]; linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (2 + (3 / 2 : ℝ)) (by
    rw [mem_sphere_iff_norm]; simp))
  -- the Taylor coefficients of `H` at `2`
  have hderiv : ∀ n, iteratedDeriv n H 2
      = (-1) ^ n * LSeries (logMul^[n] f) 2 - lam * ((-1) ^ n * n !) := by
    intro n
    have hev : LSeries f =ᶠ[𝓝 (2 : ℂ)] fun s ↦ H s + lam / (s - 1) := by
      have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by simp)] with s hs
      exact hFH s hs
    have h1 := hev.iteratedDeriv_eq n
    have hg : ContDiffAt ℂ n (fun s : ℂ ↦ (lam : ℂ) / (s - 1)) 2 :=
      contDiffAt_const.div (contDiffAt_id.sub contDiffAt_const) (by norm_num)
    rw [LSeries_iteratedDeriv n (lt_of_le_of_lt habs (by
        simp only [Complex.re_ofNat]; exact_mod_cast (by norm_num : (1 : ℝ) < 2))),
      iteratedDeriv_fun_add hH.contDiff.contDiffAt hg, iteratedDeriv_div_sub_one] at h1
    rw [h1]; ring
  set r : ℕ → ℝ := fun n ↦ (LSeries (logMul^[n] f) 2).re / (n ! : ℝ) - lam with hr
  have hre : ∀ n, ((n ! : ℂ)⁻¹ * iteratedDeriv n H 2 * ((β : ℂ) - 2) ^ n).re = t ^ n * r n := by
    intro n
    have hfac : ((n ! : ℕ) : ℝ) ≠ 0 := by positivity
    have e1 : ((β : ℂ) - 2) ^ n = (((-1) ^ n * t ^ n : ℝ) : ℂ) := by
      rw [ht]; push_cast; rw [← mul_pow]; congr 1; ring
    have e2 : ((n ! : ℂ)⁻¹ * iteratedDeriv n H 2 * ((β : ℂ) - 2) ^ n)
        = ((t ^ n / n ! : ℝ) : ℂ) * LSeries (logMul^[n] f) 2 - ((t ^ n * lam : ℝ) : ℂ) := by
      have hfc : ((n ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hfac
      have hsq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
      rw [hderiv, e1]; push_cast; field_simp
      linear_combination (LSeries (logMul^[n] f) 2 * (t : ℂ) ^ n
        - (lam : ℂ) * (n ! : ℂ) * (t : ℂ) ^ n) * hsq
    rw [e2, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, hr]
    field_simp
  have hrlow : ∀ n, -lam ≤ r n := by
    intro n
    have := (re_LSeries_logMul_two ha habs n).1
    rw [hr]; simp only
    have : 0 ≤ (LSeries (logMul^[n] f) 2).re / (n ! : ℝ) := div_nonneg this (by positivity)
    linarith
  have hr0 : 1 - lam ≤ r 0 := by
    have := (re_LSeries_logMul_two ha habs 0).2 rfl
    rw [hr]; simp only [Nat.factorial_zero, Nat.cast_one, div_one]
    linarith
  have hrabs : ∀ n, |t ^ n * r n| ≤ B * (3 / 4 : ℝ) ^ n := by
    intro n
    rw [← hre n]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
      (show (0 : ℝ) < 3 / 2 by norm_num) hH.diffContOnCl hB
    have hfac : (0 : ℝ) < n ! := by positivity
    have hβn : ‖((β : ℂ) - 2) ^ n‖ = t ^ n := by
      rw [norm_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, hβn]
    calc ((n ! : ℝ))⁻¹ * ‖iteratedDeriv n H 2‖ * t ^ n
        ≤ ((n ! : ℝ))⁻¹ * (n ! * B / (3 / 2) ^ n) * t ^ n := by gcongr
      _ = B * (t / (3 / 2)) ^ n := by
          rw [show t / (3 / 2) = t * (2 / 3) by ring, mul_pow,
            show ((3 / 2 : ℝ)) ^ n = (((2 / 3 : ℝ)) ^ n)⁻¹ by rw [← inv_pow]; norm_num]
          field_simp
      _ ≤ B * (3 / 4 : ℝ) ^ n := by
          have h34 : t / (3 / 2) ≤ 3 / 4 := by rw [div_le_iff₀ (by norm_num)]; linarith
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h34 n) hB0
  -- the Taylor series at `β`
  have hsumC := Complex.hasSum_taylorSeries_of_entire hH (2 : ℂ) (β : ℂ)
  have hsumR : HasSum (fun n ↦ t ^ n * r n) (H β).re := by
    have := Complex.reCLM.hasSum hsumC
    convert this using 1
    · funext n
      rw [← hre n]
      simp only [Function.comp_apply, Complex.reCLM_apply, smul_eq_mul]
      congr 1; ring
    · rfl
  have hsplit := hsumR.summable.sum_add_tsum_nat_add M
  rw [hsumR.tsum_eq] at hsplit
  -- the tail
  have htail : |∑' n, t ^ (n + M) * r (n + M)| ≤ 4 * B * (3 / 4 : ℝ) ^ M := by
    have hg : HasSum (fun n : ℕ ↦ B * (3 / 4 : ℝ) ^ M * (3 / 4 : ℝ) ^ n)
        (B * (3 / 4 : ℝ) ^ M * (1 - 3 / 4)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have := tsum_of_norm_bounded hg (f := fun n ↦ t ^ (n + M) * r (n + M)) (fun n ↦ by
      rw [Real.norm_eq_abs]
      refine (hrabs (n + M)).trans (le_of_eq ?_)
      rw [pow_add]; ring)
    rw [Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    norm_num; ring
  -- the head
  have hhead : 1 - lam * (M * t ^ M) ≤ ∑ n ∈ range M, t ^ n * r n := by
    have h1 : ∀ n ∈ range M, t ^ n * (-lam) ≤ t ^ n * r n := fun n _ ↦
      mul_le_mul_of_nonneg_left (hrlow n) (by positivity)
    have h0 : (0 : ℕ) ∈ range M := mem_range.mpr hM
    have h2 : ∑ n ∈ range M, t ^ n * r n
        ≥ ∑ n ∈ range M, t ^ n * (-lam) + 1 := by
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ (fun n ↦ t ^ n * (-lam)) h0]
      have := Finset.sum_le_sum (fun n hn ↦ h1 n (Finset.mem_of_mem_erase hn))
        (s := (range M).erase 0)
      simp only [pow_zero, one_mul]
      linarith
    have h3 : ∑ n ∈ range M, t ^ n ≤ M * t ^ M := by
      calc ∑ n ∈ range M, t ^ n ≤ ∑ _n ∈ range M, t ^ M :=
            Finset.sum_le_sum fun n hn ↦
              pow_le_pow_right₀ ht1 (mem_range.mp hn).le
        _ = M * t ^ M := by simp
    have h4 : ∑ n ∈ range M, t ^ n * (-lam) = -lam * ∑ n ∈ range M, t ^ n := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    have h5 := mul_le_mul_of_nonneg_left h3 hlam
    linarith
  have h6 := (abs_le.mp htail).1
  have h7 : lam * (1 / (1 - β) + M * t ^ M) = lam / (1 - β) + lam * (M * t ^ M) := by ring
  rw [h7]
  linarith
