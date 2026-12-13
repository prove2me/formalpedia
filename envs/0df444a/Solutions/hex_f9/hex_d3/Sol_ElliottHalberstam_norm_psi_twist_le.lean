-- Prove2me | solution 1 for ElliottHalberstam.norm_psi_twist_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:10.293315+00:00
-- url     : https://prove2.me/submissions/8813a517-be1e-4180-9183-9b92a75f83f9

import Mathlib
import Definitions.hex_a1.hex_f0.Def_EH_TypeIIEstimate
import Theorems.hex_1c.hex_66.Thm_ElliottHalberstam_vaughan_identity
import Theorems.hex_93.hex_0c.Thm_ElliottHalberstam_norm_sum_typeI_le
import Theorems.hex_a7.hex_c0.Thm_ElliottHalberstam_norm_sum_typeI_le_aux

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
theorem solution {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (U V N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
      ∑ e ∈ Ioc 0 V, Λ e + U * (q * Real.log N) + U * (q * ∑ e ∈ Ioc 0 V, Λ e) +
        ‖∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
          (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q)‖ := by
  have h0 := vaughan_identity U V
  have h : (Λ : ArithmeticFunction ℝ)
      + low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ) =
      low Λ V + low (μ : ArithmeticFunction ℝ) U * log
        + high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ) := by
    linear_combination h0
  have hpt : ∀ n : ℕ, (Λ n : ℂ) = (low Λ V n : ℂ)
      + ((low (μ : ArithmeticFunction ℝ) U * log) n : ℂ)
      - ((low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ)) n : ℂ)
      + ((high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ)) n : ℂ) := by
    intro n
    have h' := congrArg (fun f : ArithmeticFunction ℝ ↦ f n) h
    simp only [ArithmeticFunction.add_apply] at h'
    have h'' : Λ n = low Λ V n + (low (μ : ArithmeticFunction ℝ) U * log) n
        - (low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ)) n
        + (high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ)) n := by
      linarith
    exact_mod_cast h''
  have hsum : ∑ n ∈ Ioc 0 N, (Λ n : ℂ) * χ (n : ZMod q) =
      ∑ n ∈ Ioc 0 N, (low Λ V n : ℂ) * χ (n : ZMod q)
      + ∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * log) n : ℂ) * χ (n : ZMod q)
      - ∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * low Λ V *
          (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q)
      + ∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
          (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q) := by
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [hpt n]; ring
  have hT0 : ‖∑ n ∈ Ioc 0 N, (low Λ V n : ℂ) * χ (n : ZMod q)‖ ≤ ∑ e ∈ Ioc 0 V, Λ e := by
    calc ‖∑ n ∈ Ioc 0 N, (low Λ V n : ℂ) * χ (n : ZMod q)‖
        ≤ ∑ n ∈ Ioc 0 N, (if n ≤ V then Λ n else 0) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, low_apply]
          split_ifs
          · rw [abs_of_nonneg vonMangoldt_nonneg]
            exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)
          · simp
      _ = ∑ n ∈ (Ioc 0 N).filter (· ≤ V), Λ n := by rw [sum_filter]
      _ ≤ ∑ e ∈ Ioc 0 V, Λ e :=
          sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
            simp only [mem_filter, mem_Ioc] at hd ⊢; omega) fun _ _ _ ↦ vonMangoldt_nonneg
  rw [hsum]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_sum_typeI_le_aux hχ U V N))
  exact (norm_add_le _ _).trans (add_le_add hT0 (norm_sum_typeI_le hχ U N))
