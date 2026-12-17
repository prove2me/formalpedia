-- Prove2me | solution 1 for Young.Hybrid.norm_kappaInf_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:08:30.166176+00:00
-- url     : https://prove2.me/submissions/b907d717-dc7d-4b83-b388-9587d96095e7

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
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_30.hex_e3.Thm_Young_Hybrid_div_totient_le_rpow
import Theorems.hex_9f.hex_b3.Thm_Young_Hybrid_norm_nuFac_le
import Mathlib

/-!
# `H_∞` as a sum of pieces (blueprint, Prop. 5.5 Steps 8–9)

For fixed `g = g₁g₂` and reduced coefficients `A` on `pairs N`, the bilinear form
`Σ_{u,v} A_u \bar{A_v} restInf(g, u₁v₂, v₁u₂, t)` is `Σ_{d | g} μ(d) Σ_{j, r₀, i} P(d, j, r₀, i)`,
where `P` carries the `m₂`-range `ω₀(2m₂/2^i)` (`bilin_restInf_eq`). Each `P` is either a near
piece (bounded in `SInftyNear`) or a far piece, where `ŵ` is small.
-/

open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid
























end Young.Hybrid



open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The size of the `c`-weight**: `|κ(c)| ≤ K Q²k²r₀ V^{3ε−1}`, `V = 2^j/2`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : ℝ) (k g r₀ j : ℕ) (t : ℝ) (c : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ r₀ →
      ‖kappaInf Q ε k g r₀ j t c‖ ≤
        K * (Q ^ 2 * (k : ℝ) ^ 2 * r₀) * ((2 : ℝ) ^ j / 2) ^ (3 * ε - 1) := by
  obtain ⟨K₁, hK₁, h₁⟩ := div_totient_le_rpow hε hε1
  obtain ⟨K₂, hK₂, h₂⟩ := norm_nuFac_le hε
  refine ⟨32 * K₁ * K₂, by positivity, ?_⟩
  intro Q k g r₀ j t c hQ hk hr₀
  have hV : (0 : ℝ) < 2 ^ j / 2 := by positivity
  set V : ℝ := 2 ^ j / 2 with hVdef
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr₀' : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  have hRHS : 0 ≤ 32 * K₁ * K₂ * (Q ^ 2 * (k : ℝ) ^ 2 * r₀) * V ^ (3 * ε - 1) := by positivity
  unfold kappaInf
  split_ifs with h
  swap
  · rw [norm_zero]; exact hRHS
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [Nat.totient_zero, Nat.cast_zero, inv_zero, zero_mul, norm_zero]; exact hRHS
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hφ : (0 : ℝ) < c.totient := Nat.cast_pos.2 (Nat.totient_pos.2 hc)
  -- `c ≤ 8V`
  have hcV : (c : ℝ) ≤ 8 * V := by
    have h2 := h.2
    push_cast at h2
    have e : 4 * 2 ^ j / (k * Q) = 8 * V / (k * Q) := by rw [hVdef]; ring
    rw [e, le_div_iff₀ (by positivity)] at h2
    nlinarith [mul_le_mul hr₀' (le_refl (c : ℝ)) (by linarith) (by linarith),
      mul_le_mul (mul_le_mul hk' hQ (by linarith) (by linarith)) (le_refl (r₀ * (c : ℝ)))
        (by positivity) (by positivity)]
  have hs : ε ≤ ((ε : ℂ) + t * I).re := by simp
  have e1 : ‖(c.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)‖ = (Q * k / 2) / c.totient := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    ring
  have hy : (0 : ℝ) < 2 / (k * r₀ * c * Q) := by positivity
  have e2 : ‖(((2 / (k * r₀ * c * Q) : ℝ) : ℂ) ^ ((ε : ℂ) + t * I - 1))‖ =
      (2 / (k * r₀ * c * Q)) ^ (ε - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp
  have e3 : ‖((((2 : ℝ) ^ j / 2 : ℝ)) : ℂ) ^ ((ε : ℂ) + t * I - 1)‖ = V ^ (ε - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hV]; simp
  have b1 : (Q * k / 2) / c.totient ≤ (Q * k / 2) * (K₁ * (c : ℝ) ^ ε / c) := by
    have := h₁ c hc.ne'
    rw [div_le_iff₀ hφ] at this
    rw [div_le_iff₀ hφ]
    have : (Q * k / 2) * (K₁ * (c : ℝ) ^ ε / c) * c.totient =
        (Q * k / 2) * (K₁ * (c : ℝ) ^ ε * c.totient / c) := by ring
    rw [this]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [le_div_iff₀ hc0]; linarith
  have b2 : (2 / (k * r₀ * c * Q)) ^ (ε - 1) ≤ k * r₀ * c * Q := by
    rw [Real.rpow_sub_one hy.ne']
    have hy2 : 2 / (k * r₀ * c * Q) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul (mul_le_mul (mul_le_mul hk' hr₀' (by norm_num) (by linarith)) hc'
        (by norm_num) (by positivity)) hQ (by norm_num) (by positivity)]
    have hpow : (2 / (k * r₀ * c * Q)) ^ ε ≤ 2 := by
      calc (2 / (k * r₀ * c * Q)) ^ ε ≤ 2 ^ ε := Real.rpow_le_rpow hy.le hy2 hε.le
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
        _ = 2 := Real.rpow_one 2
    calc (2 / (k * r₀ * c * Q)) ^ ε / (2 / (k * r₀ * c * Q)) ≤ 2 / (2 / (k * r₀ * c * Q)) :=
          div_le_div_of_nonneg_right hpow hy.le
      _ = k * r₀ * c * Q := by field_simp
  have b3 : ‖nuFac c ((ε : ℂ) + t * I)‖ ≤ K₂ * (c : ℝ) ^ ε := h₂ c hc.ne' _ hs
  have b4 : (c : ℝ) ^ ε * (c : ℝ) ^ ε ≤ 64 * V ^ (2 * ε) := by
    have h8 : (c : ℝ) ^ ε ≤ 8 * V ^ ε := by
      calc (c : ℝ) ^ ε ≤ (8 * V) ^ ε := Real.rpow_le_rpow hc0.le hcV hε.le
        _ = 8 ^ ε * V ^ ε := Real.mul_rpow (by norm_num) hV.le
        _ ≤ 8 ^ (1 : ℝ) * V ^ ε := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1) (Real.rpow_nonneg hV.le ε)
        _ = 8 * V ^ ε := by rw [Real.rpow_one]
    have e : V ^ (2 * ε) = V ^ ε * V ^ ε := by
      rw [← Real.rpow_add hV]; ring_nf
    rw [e]
    have := Real.rpow_nonneg hc0.le ε
    nlinarith [Real.rpow_nonneg hV.le ε]
  have e4 : V ^ (2 * ε) * V ^ (ε - 1) = V ^ (3 * ε - 1) := by
    rw [← Real.rpow_add hV]; ring_nf
  rw [norm_mul, e1, norm_mul, norm_mul, e2, e3]
  calc (Q * k / 2) / c.totient * ((2 / (k * r₀ * c * Q)) ^ (ε - 1) *
        ‖nuFac c ((ε : ℂ) + t * I)‖ * V ^ (ε - 1))
      ≤ (Q * k / 2) * (K₁ * (c : ℝ) ^ ε / c) * ((k * r₀ * c * Q) * (K₂ * (c : ℝ) ^ ε) *
          V ^ (ε - 1)) := by
        gcongr
    _ = (K₁ * K₂ / 2) * (Q ^ 2 * (k : ℝ) ^ 2 * r₀) * ((c : ℝ) ^ ε * (c : ℝ) ^ ε) *
          V ^ (ε - 1) := by
        field_simp
    _ ≤ (K₁ * K₂ / 2) * (Q ^ 2 * (k : ℝ) ^ 2 * r₀) * (64 * V ^ (2 * ε)) * V ^ (ε - 1) := by
        gcongr
    _ = 32 * K₁ * K₂ * (Q ^ 2 * (k : ℝ) ^ 2 * r₀) * V ^ (3 * ε - 1) := by
        rw [← e4]; ring
