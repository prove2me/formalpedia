-- Prove2me | solution 1 for Young.Hybrid.norm_aSmall_self_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:25:37.257007+00:00
-- url     : https://prove2.me/submissions/1c2b83e7-cb18-4771-8add-a93de0dce2fb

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
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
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
import Theorems.hex_79.hex_d4.Thm_Young_Hybrid_sum_kap0_le
import Mathlib

/-!
# The diagonal terms of the main-term difference (blueprint, Section 5.5)

`Σ_{r ∣ m^∞} Σ_{χ, c r ≤ Y} |κ₀(c, K)| ≪_ε Y^{1+2ε} m^ε K^ε`, which bounds both diagonals.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid









end Young.Hybrid



open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **The diagonal of `S^{(0)}_{≤Y}`**, per pair. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q Y : ℝ) (k : ℕ) (x : ℕ × ℕ), k ≠ 0 → 1 ≤ Y → x.1 ≠ 0 → x.2 ≠ 0 →
      ‖aSmall Q Y k x x‖ ≤
        C * Y ^ (1 + 2 * ε) * (k : ℝ) ^ ε * ((k * (x.1 * x.2 * x.1 * x.2) : ℕ) : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := sum_kap0_le hε hε1
  refine ⟨C, hC, fun Q Y k x hk hY hx1 hx2 ↦ ?_⟩
  have hK : k * (x.1 * x.2 * x.1 * x.2) ≠ 0 := by positivity
  refine le_trans ?_ (h ⌊2 * Q⌋₊ k _ Y hk hK hY)
  unfold aSmall moduliW
  refine (norm_sum_le _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun χ _ ↦ (norm_sum_le _ _).trans (sum_le_sum fun r _ ↦ ?_)
  split_ifs with h1 h2
  · have hc : ‖(χ.2 x.1 * conj (χ.2 x.2)) * conj (χ.2 x.1 * conj (χ.2 x.2))‖ ≤ 1 := by
      rw [norm_mul, RCLike.norm_conj, norm_mul, RCLike.norm_conj]
      have a := DirichletCharacter.norm_le_one χ.2 x.1
      have b := DirichletCharacter.norm_le_one χ.2 x.2
      have a0 := norm_nonneg (χ.2 x.1)
      have b0 := norm_nonneg (χ.2 x.2)
      calc ‖χ.2 x.1‖ * ‖χ.2 x.2‖ * (‖χ.2 x.1‖ * ‖χ.2 x.2‖) ≤ 1 * 1 * (1 * 1) := by gcongr
        _ = 1 := by ring
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hc
  · exact absurd ⟨h1.2.2.2, h1.1⟩ h2
  · rw [norm_zero]; exact norm_nonneg _
  · rw [norm_zero]
