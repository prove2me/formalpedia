-- Prove2me | solution 1 for ThreePrimes.norm_sum_typeI_conv_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:27:16.426007+00:00
-- url     : https://prove2.me/submissions/aa48f9bb-7d54-449e-9e11-f30fb06ea444

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov
import Theorems.hex_07.hex_ef.Thm_ElliottHalberstam_norm_dirichlet_mul_le
import Theorems.hex_ef.hex_69.Thm_ThreePrimes_sum_Ioc_e_eq
import Theorems.hex_07.hex_a2.Thm_ThreePrimes_sum_conv_mul_weight
import Theorems.hex_9f.hex_0d.Thm_ThreePrimes_sum_typeI_le
import Theorems.hex_ee.hex_61.Thm_ThreePrimes_norm_lowconv_le

section
open Finset

namespace ElliottHalberstam

theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam
end

section
open Finset Complex ArithmeticFunction

namespace ThreePrimes

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp]
  simp

end ThreePrimes
end

section
open Finset Complex ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

theorem norm_sum_Ioc_e_le (a b : ℕ) (β : ℝ) : ‖∑ n ∈ Ioc a b, e (n * β)‖ ≤ (b - a : ℕ) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_e, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, le_refl]

theorem norm_sum_Ioc_e_mul_distInt_le (a b : ℕ) (β : ℝ) :
    ‖∑ n ∈ Ioc a b, e (n * β)‖ * (2 * distInt β) ≤ 1 := by
  rw [sum_Ioc_e_eq, norm_mul, norm_e, one_mul]
  exact norm_dirichlet_mul_le _ β

end ThreePrimes
end

section
open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ThreePrimes

theorem e_mul_comm (m k : ℕ) (α : ℝ) : e (((m * k : ℕ) : ℝ) * α) = e (k * (α * m)) := by
  congr 1
  push_cast
  ring

theorem lowconv_eq_zero (U V m : ℕ) (hm : U * V < m) :
    (low (μ : ArithmeticFunction ℝ) U * low Λ V) m = 0 := by
  rw [mul_apply]
  refine sum_eq_zero fun x hx ↦ ?_
  have hx' := (Nat.mem_divisorsAntidiagonal.1 hx).1
  rw [low_apply, low_apply]
  by_cases h1 : x.1 ≤ U
  · by_cases h2 : x.2 ≤ V
    · exfalso
      have := Nat.mul_le_mul h1 h2
      omega
    · simp [h2]
  · simp [h1]

end ThreePrimes
end

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes
theorem solution {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U V : ℕ} (hN : 1 ≤ N) (hUV : U * V ≤ N) :
    ‖∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * low Λ V *
        (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α)‖ ≤
      Real.log (N + 1) * TI q N (U * V) := by
  have hlogN : 0 < Real.log (N + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  set c := low (μ : ArithmeticFunction ℝ) U * low Λ V with hc
  set G : ℕ → ℝ := fun m ↦ |c m| * ‖∑ k ∈ Ioc 0 (N / m), e (k * (α * m))‖ with hG
  rw [sum_conv_mul_weight]
  have hzeta : ∀ m, ∑ k ∈ Ioc 0 (N / m), (((ζ : ArithmeticFunction ℝ) k : ℝ) : ℂ) *
      e (((m * k : ℕ) : ℝ) * α) = ∑ k ∈ Ioc 0 (N / m), e (k * (α * m)) := by
    intro m
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [mem_Ioc] at hk
    rw [natCoe_apply, zeta_apply, if_neg (by omega), e_mul_comm]
    simp
  simp_rw [hzeta]
  have h1 : ‖∑ m ∈ Ioc 0 N, ((c m : ℝ) : ℂ) * ∑ k ∈ Ioc 0 (N / m), e (k * (α * m))‖ ≤
      ∑ m ∈ Ioc 0 (U * V), G m := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    calc ∑ m ∈ Ioc 0 N, ‖((c m : ℝ) : ℂ) * ∑ k ∈ Ioc 0 (N / m), e (k * (α * m))‖
        = ∑ m ∈ Ioc 0 N, if m ≤ U * V then G m else 0 := by
          refine sum_congr rfl fun m _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          split_ifs with h
          · rfl
          · rw [lowconv_eq_zero U V m (by omega)]; simp
      _ = ∑ m ∈ Ioc 0 (U * V), G m := by
          rw [← sum_filter]
          congr 1
          ext m
          simp only [mem_filter, mem_Ioc]
          omega
  refine h1.trans ?_
  apply sum_typeI_le hq hcop hα hlogN G
  · intro m hm
    simp only [mem_Ioc] at hm
    have hmN : m ≤ N := hm.2.trans hUV
    have hc1 : |c m| ≤ Real.log (N + 1) := (norm_lowconv_le U V m).trans
      (Real.log_le_log (by exact_mod_cast hm.1) (by
        have : (m : ℝ) ≤ N := by exact_mod_cast hmN
        linarith))
    have hgeo := norm_sum_Ioc_e_le 0 (N / m) (α * m)
    simp only [Nat.sub_zero] at hgeo
    have hX : ((N / m : ℕ) : ℝ) ≤ N / m := Nat.cast_div_le
    calc G m ≤ Real.log (N + 1) * ((N / m : ℕ) : ℝ) :=
          mul_le_mul hc1 hgeo (norm_nonneg _) hlogN.le
      _ ≤ Real.log (N + 1) * (N / m) := mul_le_mul_of_nonneg_left hX hlogN.le
  · intro m hm
    simp only [mem_Ioc] at hm
    have hmN : m ≤ N := hm.2.trans hUV
    have hc1 : |c m| ≤ Real.log (N + 1) := (norm_lowconv_le U V m).trans
      (Real.log_le_log (by exact_mod_cast hm.1) (by
        have : (m : ℝ) ≤ N := by exact_mod_cast hmN
        linarith))
    have hgeo := norm_sum_Ioc_e_mul_distInt_le 0 (N / m) (α * m)
    have h0 : 0 ≤ ‖∑ k ∈ Ioc 0 (N / m), e (k * (α * m))‖ * distInt (α * m) :=
      mul_nonneg (norm_nonneg _) (distInt_nonneg _)
    calc G m * distInt (α * m) =
          |c m| * (‖∑ k ∈ Ioc 0 (N / m), e (k * (α * m))‖ * distInt (α * m)) := by
            simp only [hG]; ring
      _ ≤ Real.log (N + 1) * 1 := mul_le_mul hc1 (by linarith) h0 hlogN.le
      _ = Real.log (N + 1) := mul_one _
