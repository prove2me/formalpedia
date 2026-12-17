-- Prove2me | solution 1 for Young.Hybrid.om_term_sep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:27:15.559481+00:00
-- url     : https://prove2.me/submissions/31232cf8-cd86-4cf5-a10e-7308e16db02e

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
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_2f.hex_4f.Thm_Young_Hybrid_mem_pairs_iff
import Theorems.hex_41.hex_7c.Thm_Young_Hybrid_om_summand_eq
import Theorems.hex_3f.hex_3f.Thm_Young_Hybrid_sum_omega0_eq_one
import Theorems.hex_a2.hex_c1.Thm_Young_Hybrid_sum_swap3
import Mathlib

set_option maxHeartbeats 1600000

/-!
# The sum `S^{(0)}_{∞,2}` (blueprint, Section 5.5)

The weight `R_Ω(g; m₁, m₂)` is expanded into pieces `(d, r₀, j, i, S, χ)` exactly as the near
pieces of `S_∞`, at `s = 1`, with the conductor weight
`κ_Ω(c) = 1[(c, kg) = 1] 1[4·2^j/(kQ) < r₀c ≤ Y/g] ν_c(1)/φ(c)`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid




































end Young.Hybrid



set_option maxHeartbeats 1600000
open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **One `(u, v)` term of the `Ω` form, separated.** -/
theorem solution (w : YWeight) {Q T Y N : ℝ} {k B g : ℕ} (J₀ : ℕ → ℕ) (hk : k ≠ 0)
    (hg : g ≠ 0) (A : ℕ × ℕ → ℂ) {I : ℕ} (hI : ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ≤ 2 ^ I)
    {u v : ℕ × ℕ} (hu : u ∈ pairs N) (hv : v ∈ pairs N) :
    A u * conj (A v) * ROm w Q T Y k B J₀ g (u.1 * v.2) (v.1 * u.2) =
      ∑ i ∈ range (I + 2), ∑ d ∈ g.divisors, ∑ r ∈ Icc 1 B, ∑ j ∈ range (J₀ g + 2),
        ∑ S ∈ (primeBox (k * g) N).powerset, ∑ x ∈ allPrim B,
          (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) *
            (∏ p ∈ S, sepF 1 p) * (kapOm Q Y k g r j x.1 *
              (if orthCond (d * k * r) u v then
                twist (sepCoeff A (k * g) S 1) x u * conj (twist (sepCoeff' A (k * g) S 1) x v) *
                  wHat w T (logRatio u v) *
                  fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) 1
                    (ptSep (2 ^ i / 2) (2 ^ j / 2) (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))
              else 0)) := by
  obtain ⟨hu1, hu2, -⟩ := mem_pairs hu
  obtain ⟨hv1, hv2, -⟩ := mem_pairs hv
  -- the dyadic partition in `m₂`
  have hpart : ∑ i ∈ range (I + 2), (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) = 1 := by
    have h1 : (1 / 2 : ℝ) ≤ ((v.1 * u.2 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((v.1 * u.2 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hv1 hu2
      linarith
    have h2 : ((v.1 * u.2 : ℕ) : ℝ) ≤ 2 ^ I := by
      refine le_trans ?_ hI
      have a : v.1 ≤ ⌊N⌋₊ := (mem_pairs_iff.1 hv).1.2
      have b : u.2 ≤ ⌊N⌋₊ := (mem_pairs_iff.1 hu).2.1.2
      exact_mod_cast Nat.mul_le_mul a b
    rw [← Complex.ofReal_sum, sum_omega0_eq_one h1 h2, Complex.ofReal_one]
  have hROm : ROm w Q T Y k B J₀ g (u.1 * v.2) (v.1 * u.2) =
      (if v.1 * u.2 < u.1 * v.2 then wHat w T (Real.log ((u.1 * v.2 : ℕ) : ℝ) - Real.log ((v.1 * u.2 : ℕ) : ℝ)) else 0) *
        wGen B k g (u.1 * v.2) (v.1 * u.2) (fun _ r c ↦ hOm Q k (J₀ g) (u.1 * v.2 - v.1 * u.2) (Y / g) (r * c)) := by
    unfold ROm; split_ifs <;> simp
  have h1 : A u * conj (A v) * ROm w Q T Y k B J₀ g (u.1 * v.2) (v.1 * u.2) = ∑ i ∈ range (I + 2),
      A u * conj (A v) * ROm w Q T Y k B J₀ g (u.1 * v.2) (v.1 * u.2) * (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) := by
    rw [← mul_sum, hpart, mul_one]
  rw [h1]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hROm]
  unfold wGen hOm
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun d _ ↦ ?_
  refine sum_congr rfl fun r _ ↦ ?_
  conv_rhs => rw [sum_swap3]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hsm : ∀ p, p.Prime → p ∣ r → p ∣ k * g
  swap
  · simp [hsm]
  rw [show ∀ (P : Prop) [Decidable P] (f : ℕ → ℂ), (if P then ∑ j ∈ range (J₀ g + 2), f j else 0) =
      ∑ j ∈ range (J₀ g + 2), (if P then f j else 0) from fun P _ f ↦ by split_ifs <;> simp]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  have e := om_summand_eq w (Q := Q) (T := T) (Y := Y) (d := d) hk hg hsm A hu hv x i j
  rw [if_pos hsm, mul_one]
  have e2 := congrArg (fun z ↦ (μ d : ℂ) * z) e
  simp only [mul_sum] at e2
  convert e2 using 1
  · ring
  · exact sum_congr rfl fun S _ ↦ by ring
