-- Prove2me | solution 1 for Young.Hybrid.pair_size
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:12:32.544117+00:00
-- url     : https://prove2.me/submissions/a98eb71e-072a-43f1-90cc-afd2854aecbd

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
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_12.hex_d5.Thm_Young_Hybrid_pair_facts
import Mathlib

/-!
# The far part of the main-term difference (blueprint, Section 5.5)

The far weight `R_far` vanishes unless `m₁ − m₂ > 2^{J₀(g)}`. With `α` supported in a dyadic box
and `2^{J₀(g)} g ≥ 4 N₁ N₂ Lam`, such pairs have `log(m₁/m₂) > Lam`, so `W` is tiny there.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

















end Young.Hybrid



open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

/-- Size facts for a pair of pairs: `g ≤ N`, `m₁, m₂ ≤ N²`. -/
theorem solution {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) ≤ N ∧
      (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ) ≤ N ^ 2 ∧
      (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ) ≤ N ^ 2 := by
  obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
  obtain ⟨hx1, hx2, hxN⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, hyN⟩ := mem_pairs hy
  have hx1R : (1 : ℝ) ≤ x.1 := by exact_mod_cast hx1
  have hx2R : (1 : ℝ) ≤ x.2 := by exact_mod_cast hx2
  have hy1R : (1 : ℝ) ≤ y.1 := by exact_mod_cast hy1
  have hy2R : (1 : ℝ) ≤ y.2 := by exact_mod_cast hy2
  have hGle : Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 ≤ x.1 * x.2 :=
    Nat.mul_le_mul (Nat.gcd_le_left _ (by omega)) (Nat.gcd_le_left _ (by omega))
  have hGR : (1 : ℝ) ≤ ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) := by exact_mod_cast hG
  have hx1N : (x.1 : ℝ) ≤ N := by nlinarith
  have hy2N : (y.2 : ℝ) ≤ N := by nlinarith
  have hy1N : (y.1 : ℝ) ≤ N := by nlinarith
  have hx2N : (x.2 : ℝ) ≤ N := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) ≤ ((x.1 * x.2 : ℕ) : ℝ) := by
          exact_mod_cast hGle
      _ ≤ N := by push_cast; exact hxN
  · have e : ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) *
        (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ) = (x.1 : ℝ) * y.2 := by
      exact_mod_cast h1.symm
    have hm0 : (0 : ℝ) ≤ (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have e : ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) *
        (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ) = (y.1 : ℝ) * x.2 := by
      exact_mod_cast h2.symm
    have hm0 : (0 : ℝ) ≤ (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ) := Nat.cast_nonneg _
    nlinarith
