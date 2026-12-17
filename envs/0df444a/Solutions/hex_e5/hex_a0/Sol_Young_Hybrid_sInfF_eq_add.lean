-- Prove2me | solution 1 for Young.Hybrid.sInfF_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:31:02.584208+00:00
-- url     : https://prove2.me/submissions/b01ff9f1-d3ef-4d2c-b1b2-6b3fdac568c6

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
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
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_5b.hex_d6.Thm_Young_Hybrid_sum_r_split
import Mathlib

/-!
# `O₊` = residue part + shifted part (blueprint, Prop. 5.5, Step 8)

Combining character detection (`sum_offPlus_detect`) with the split and shifted `r`-sum
(`sum_r_split`), the `O₊` summand `sInfF g₁ g₂ x y` becomes `mainInfF + shiftInfF`
(`sInfF_eq_add`), for every `g₁, g₂` with `m₂ ≥ 1`. In particular this holds in each term of the
Möbius expansion, so (`sum_offPlus_main_shift`)

`∑_q w(q/Q) qk O₊(qk) = ∑_{g,e} μμ ∑_{x,y} 1[…] mainInfF + ∑_{g,e} μμ ∑_{x,y} 1[…] shiftInfF`.

The residue part carries `w̃^♯(1) P(1) ν_c(1) δ(1)` and no power of `D`; the shifted part carries
`(2D/(k r₀ c Q))^{ε+iy−1}` on the line `Re s = ε`.
-/

open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid





theorem sum_r_eq_add (w : YWeight) {Q ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {d k g B m₁ m₂ J : ℕ} (hd : d ∣ g) (hg : g ≠ 0) (hk : k ≠ 0) (hm : m₂ < m₁) (hm₂ : 0 < m₂)
    (hB : 4 * ((m₁ - m₂ : ℕ) : ℝ) / (k * Q) ≤ B) (hJ : ((m₁ - m₂ : ℕ) : ℝ) ≤ 2 ^ J) :
    ∑ r ∈ Icc 1 B, ((d * k * r).totient : ℂ)⁻¹ *
        (∑ χ : DirichletCharacter ℂ (d * k * r), χ m₁ * conj (χ m₂)) *
        wInf w Q ((m₁ - m₂ : ℕ) : ℝ) k r =
      rMain w Q k g d B J m₁ m₂ + rShift w Q ε k g d B J m₁ m₂ := by
  rw [sum_r_split w hQ hε hε1 hd hg hk hm hm₂ hB hJ]
  unfold rMain rShift
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r₀ _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · ring
  · ring





theorem mOne_le {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) (g₁ g₂ : ℕ) :
    mOne g₁ g₂ x y ≤ ⌊N⌋₊ * ⌊N⌋₊ := by
  have hb1 : x.1 ≤ ⌊N⌋₊ := (mem_Icc.1 (mem_product.1 (mem_filter.1 hx).1).1).2
  have hb2 : y.2 ≤ ⌊N⌋₊ := (mem_Icc.1 (mem_product.1 (mem_filter.1 hy).1).2).2
  exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans hb1) ((Nat.div_le_self _ _).trans hb2)





end Young.Hybrid



open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

/-- **The `O₊` summand splits** into its residue and shifted parts, for `g₁, g₂ ≥ 1` with
`m₂ ≥ 1`, when `B ≥ 4⌊N⌋²/(kQ)` and `2^J ≥ ⌊N⌋²`. -/
theorem solution (w : YWeight) {Q T N ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k B J : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ)
    (hB : 4 * ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) / (k * Q) ≤ B) (hJ : ⌊N⌋₊ * ⌊N⌋₊ ≤ 2 ^ J)
    {g₁ g₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N)
    (hm₂ : 0 < mTwo g₁ g₂ x y) :
    sInfF w Q T k B α g₁ g₂ x y =
      mainInfF w Q T k B J α g₁ g₂ x y + shiftInfF w Q T ε k B J α g₁ g₂ x y := by
  unfold sInfF mainInfF shiftInfF
  split_ifs with hm
  · rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun d hd ↦ ?_
    rw [← mul_add]
    congr 1
    have hDle : mOne g₁ g₂ x y - mTwo g₁ g₂ x y ≤ ⌊N⌋₊ * ⌊N⌋₊ :=
      (Nat.sub_le _ _).trans (mOne_le hx hy g₁ g₂)
    have hDle' : ((mOne g₁ g₂ x y - mTwo g₁ g₂ x y : ℕ) : ℝ) ≤ ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast hDle
    have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    refine (sum_r_eq_add w hQ hε hε1 (Nat.dvd_of_mem_divisors hd)
      (mul_ne_zero hg₁ hg₂) hk hm hm₂ (le_trans ?_ hB) ?_)
    · gcongr
    · have : ((mOne g₁ g₂ x y - mTwo g₁ g₂ x y : ℕ) : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) := by
        exact_mod_cast hDle.trans hJ
      simpa using this
  · ring
