-- Prove2me | solution 1 for Young.Hybrid.exists_main_diag_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:30:19.602311+00:00
-- url     : https://prove2.me/submissions/c43dc2e9-49a3-4662-94e9-cf9504433d0e

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_29.hex_c2.Def_Young_Hybrid_MainAssembly
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_83.hex_e8.Def_Young_Hybrid_MainOm
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_56.hex_04.Thm_Young_Hybrid_card_divisors_le_rpow
import Theorems.hex_f4.hex_79.Thm_Young_Hybrid_integral_w_abs_div_le
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_f6.hex_35.Thm_Young_Hybrid_norm_aSmall_self_le
import Theorems.hex_5f.hex_2a.Thm_Young_Hybrid_norm_wGen_hDw_le
import Theorems.hex_a8.hex_fe.Thm_Young_Hybrid_norm_wHat_le
import Mathlib

/-!
# The main-term difference (blueprint, Section 5.5)

`S^{(0)}_{≤Y} − (S^{(0)}_∞ + conj)` is split into its diagonal, the error sum `𝒟`, the sum
`S^{(0)}_{∞,2}` and the far part, each of which is bounded in the earlier files.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid









theorem norm_sq_mul_le {a b : ℂ} {M : ℝ} (h : ‖b‖ ≤ M) : ‖a * conj a * b‖ ≤ ‖a‖ ^ 2 * M := by
  rw [norm_mul, norm_mul, RCLike.norm_conj, ← sq]
  exact mul_le_mul_of_nonneg_left h (by positivity)



end Young.Hybrid



open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

/-- The two diagonal terms of the main-term difference. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 0 < T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q Y : ℝ) (k B : ℕ) (N : ℝ) (α : ℕ × ℕ → ℂ), k ≠ 0 → 1 ≤ Y → 1 ≤ N →
    ‖∑ x ∈ pairs N, α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x‖ +
        ‖∑ x ∈ pairs N, α x * conj (α x) *
          RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)‖ ≤
      C * Bw * T * Y ^ (1 + 2 * ε) * ((k : ℝ) * N) ^ ε * (((k : ℝ) * N) ^ 2) ^ ε *
        ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  obtain ⟨C₁, hC₁, ha⟩ := norm_aSmall_self_le hε hε1
  obtain ⟨C₂, hC₂, hw⟩ := norm_wGen_hDw_le hε hε1
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow hε
  refine ⟨4 * (C₁ + Cd * (2 * C₂)), by positivity, ?_⟩
  intro w T Bw hT hB Q Y k B N α hk hY hN
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have hKN : (1 : ℝ) ≤ k * N := one_le_mul_of_one_le_of_one_le hk1 hN
  set P : ℝ := ((k : ℝ) * N) ^ ε
  set P2 : ℝ := (((k : ℝ) * N) ^ 2) ^ ε
  have hP : 1 ≤ P := Real.one_le_rpow hKN hε.le
  have hP2 : 1 ≤ P2 := Real.one_le_rpow (by nlinarith) hε.le
  have hPP : P * P = P2 := by
    show ((k : ℝ) * N) ^ ε * ((k : ℝ) * N) ^ ε = (((k : ℝ) * N) ^ 2) ^ ε
    rw [sq, ← Real.mul_rpow (by positivity) (by positivity)]
  have hWh : ∀ L, ‖wHat w T L‖ ≤ 4 * Bw * T := fun L ↦
    (norm_wHat_le w T L).trans (integral_w_abs_div_le w hT hB)
  have hYp : 0 ≤ Y ^ (1 + 2 * ε) := by positivity
  -- size facts on the pairs
  have hsz : ∀ x ∈ pairs N, x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ ((x.1 * x.2 : ℕ) : ℝ) ≤ N := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := mem_pairs hx
    refine ⟨by omega, by omega, by push_cast; exact h3⟩
  have hgN : ∀ x ∈ pairs N, ((k * (x.1 * x.2) : ℕ) : ℝ) ≤ k * N := by
    intro x hx
    push_cast
    have := (hsz x hx).2.2; push_cast at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hA : ∀ x ∈ pairs N, ‖wHat w T (logRatio x x) * aSmall Q Y k x x‖ ≤
      4 * Bw * T * (C₁ * Y ^ (1 + 2 * ε) * P * P2) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hsz x hx
    rw [norm_mul]
    refine mul_le_mul (hWh _) ((ha Q Y k x hk hY h1 h2).trans ?_) (norm_nonneg _) (by positivity)
    have e1 : (k : ℝ) ^ ε ≤ P := Real.rpow_le_rpow (by positivity) (by nlinarith) hε.le
    have e2 : ((k * (x.1 * x.2 * x.1 * x.2) : ℕ) : ℝ) ^ ε ≤ P2 := by
      refine Real.rpow_le_rpow (by positivity) ?_ hε.le
      have := hgN x hx
      have h0 : (0 : ℝ) ≤ ((k * (x.1 * x.2) : ℕ) : ℝ) := by positivity
      calc ((k * (x.1 * x.2 * x.1 * x.2) : ℕ) : ℝ) ≤ ((k * (x.1 * x.2) : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
              (Nat.cast_nonneg (α := ℝ) (x.1 * x.2))) (sub_nonneg.2 hk1),
              mul_nonneg (Nat.cast_nonneg (α := ℝ) x.1) (Nat.cast_nonneg (α := ℝ) x.2)]
        _ ≤ ((k : ℝ) * N) ^ 2 := pow_le_pow_left₀ h0 this 2
    have hC1Y : 0 ≤ C₁ * Y ^ (1 + 2 * ε) := by positivity
    calc C₁ * Y ^ (1 + 2 * ε) * (k : ℝ) ^ ε * ((k * (x.1 * x.2 * x.1 * x.2) : ℕ) : ℝ) ^ ε
        ≤ C₁ * Y ^ (1 + 2 * ε) * P * ((k * (x.1 * x.2 * x.1 * x.2) : ℕ) : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hC1Y) (by positivity)
      _ ≤ C₁ * Y ^ (1 + 2 * ε) * P * P2 :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
  have hD : ∀ x ∈ pairs N, ‖RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)‖ ≤
      4 * Bw * T * (Cd * (2 * C₂) * Y ^ (1 + 2 * ε) * P * P2) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hsz x hx
    have hm1 : mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x = 1 := by
      simp [mOne, Nat.gcd_self, Nat.div_self (Nat.pos_of_ne_zero h1),
        Nat.div_self (Nat.pos_of_ne_zero h2)]
    have hm2 : mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x = 1 := by
      simp [mTwo, Nat.gcd_self, Nat.div_self (Nat.pos_of_ne_zero h1),
        Nat.div_self (Nat.pos_of_ne_zero h2)]
    rw [hm1, hm2, Nat.gcd_self, Nat.gcd_self]
    unfold RD
    rw [norm_mul]
    have hg : x.1 * x.2 ≠ 0 := mul_ne_zero h1 h2
    have hW := hw Y k B (x.1 * x.2) 1 1 hk hg (by simp [hk, hg]) hY
    refine mul_le_mul (hWh _) (hW.trans ?_) (norm_nonneg _) (by positivity)
    have hkg := hgN x hx
    have e0 : ((x.1 * x.2 : ℕ) : ℝ) ^ ε ≤ P := by
      refine Real.rpow_le_rpow (by positivity) ?_ hε.le
      have := h3
      nlinarith [Nat.cast_nonneg (α := ℝ) (x.1 * x.2)]
    have e1 : ((k * (x.1 * x.2) : ℕ) : ℝ) ^ ε ≤ P :=
      Real.rpow_le_rpow (by positivity) hkg hε.le
    have e2 : ((k * (x.1 * x.2) * (1 * 1) : ℕ) : ℝ) ^ ε ≤ P := by
      rw [mul_one, mul_one]; exact e1
    have hdv : (#(x.1 * x.2).divisors : ℝ) ≤ Cd * P :=
      (hdiv _ hg).trans (mul_le_mul_of_nonneg_left e0 (by linarith))
    have hC2Y : 0 ≤ C₂ * Y ^ (1 + 2 * ε) := by positivity
    calc (#(x.1 * x.2).divisors : ℝ) * (2 * (C₂ * Y ^ (1 + 2 * ε) *
          ((k * (x.1 * x.2) : ℕ) : ℝ) ^ ε * ((k * (x.1 * x.2) * (1 * 1) : ℕ) : ℝ) ^ ε))
        ≤ (Cd * P) * (2 * (C₂ * Y ^ (1 + 2 * ε) * P * P)) := by
          refine mul_le_mul hdv ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_left e1 hC2Y) e2 (by positivity)
            (by positivity)
      _ = Cd * (2 * C₂) * Y ^ (1 + 2 * ε) * P * (P * P) := by ring
      _ = Cd * (2 * C₂) * Y ^ (1 + 2 * ε) * P * P2 := by
          rw [hPP]
  have e1 := norm_sum_le (pairs N) fun x ↦
    α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x
  have e2 := norm_sum_le (pairs N) fun x ↦ α x * conj (α x) *
          RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
  have s1 : ∑ x ∈ pairs N, ‖α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x‖ ≤
      ∑ x ∈ pairs N, ‖α x‖ ^ 2 * (4 * Bw * T * (C₁ * Y ^ (1 + 2 * ε) * P * P2)) :=
    sum_le_sum fun x hx ↦ by rw [mul_assoc]; exact norm_sq_mul_le (hA x hx)
  have s2 : ∑ x ∈ pairs N, ‖α x * conj (α x) *
          RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)‖ ≤
      ∑ x ∈ pairs N, ‖α x‖ ^ 2 * (4 * Bw * T * (Cd * (2 * C₂) * Y ^ (1 + 2 * ε) * P * P2)) :=
    sum_le_sum fun x hx ↦ norm_sq_mul_le (hD x hx)
  rw [← sum_mul] at s1 s2
  have : ∀ S : ℝ, S * (4 * Bw * T * (C₁ * Y ^ (1 + 2 * ε) * P * P2)) +
      S * (4 * Bw * T * (Cd * (2 * C₂) * Y ^ (1 + 2 * ε) * P * P2)) =
      4 * (C₁ + Cd * (2 * C₂)) * Bw * T * Y ^ (1 + 2 * ε) * P * P2 * S := fun S ↦ by ring
  rw [← this]
  linarith
