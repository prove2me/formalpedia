-- Prove2me | solution 1 for Young.Hybrid.aSmall_eq_wGen
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:15:09.102872+00:00
-- url     : https://prove2.me/submissions/e1bfbf44-d709-4503-b544-26d137f44679

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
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
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_4f.hex_3b.Thm_Young_Hybrid_aSmall_term_eq
import Theorems.hex_06.hex_ef.Thm_Young_Hybrid_char_eq_indC
import Theorems.hex_2a.hex_8e.Thm_Young_Hybrid_coprime_mOne_mTwo
import Theorems.hex_14.hex_b8.Thm_Young_Hybrid_dvd_sub_detect
import Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
import Theorems.hex_12.hex_d5.Thm_Young_Hybrid_pair_facts
import Theorems.hex_6e.hex_63.Thm_Young_Hybrid_sum_moebius_smooth_kg
import Mathlib

/-!
# The key Möbius identity for the main term (blueprint, Section 5.5)

For coprime `g, k` and `D ≠ 0`,
`∑_{d ∣ g} μ(d) ∑_{r₀ ∣ (kg)^∞} [d k r₀ ∣ D] F(d r₀) = ∑_{r ∣ k^∞} [k r ∣ D] F(r)`.
Grouping by `n = d r₀`, the weight of `n` is `∑_{d ∣ (g, n)} μ(d) = [(g, n) = 1]`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid







theorem indC_eq_dvd {m₁ m₂ ℓ : ℕ} (hc : Nat.Coprime m₁ m₂) (hlt : m₂ < m₁) (hℓ : ℓ ≠ 0) :
    indC m₁ m₂ ℓ = if ℓ ∣ m₁ - m₂ then 1 else 0 := by
  rw [← char_eq_indC hℓ, dvd_sub_detect hc hlt hℓ]





















theorem coprime_gcd_k {x y : ℕ × ℕ} {k : ℕ} (hxk : Nat.Coprime (x.1 * x.2) k) :
    Nat.Coprime (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) k :=
  Nat.Coprime.coprime_dvd_left (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) hxk











end Young.Hybrid



open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **`a_small` in the common form**: by the key identity,
`a_small(x, y) = W[(d, r₀, c) ↦ 1[c d r₀ ≤ Y]]`. -/
theorem solution {N Q Y : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N)
    (hlt : y.1 * x.2 < x.1 * y.2) {k B : ℕ} (hk : k ≠ 0) (hxk : Nat.Coprime (x.1 * x.2) k)
    (hY : Y ≤ 2 * Q) (hB : ⌊2 * Q⌋₊ ≤ B) (hDB : x.1 * y.2 ≤ B) :
    aSmall Q Y k x y = wGen B k (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
      (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
      (fun d r₀ c ↦ if ((c * (d * r₀) : ℕ) : ℝ) ≤ Y then 1 else 0) := by
  obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
  have hgk := coprime_gcd_k (y := y) hxk
  set G := Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 with hGdef
  set m₁ := mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y with hm₁
  set m₂ := mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y with hm₂
  have hm : m₂ < m₁ := by
    rw [h1, h2] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
  have hcm := coprime_mOne_mTwo hx hy
  have hD0 : m₁ - m₂ ≠ 0 := by omega
  have hDB' : m₁ - m₂ ≤ B := by
    have : m₁ ≤ x.1 * y.2 := by rw [h1]; exact Nat.le_mul_of_pos_left _ hG
    omega
  set K := k * G * (m₁ * m₂)
  set Φ : (Σ j : ℕ, DirichletCharacter ℂ j) → ℂ := fun χ ↦
    if Nat.Coprime χ.1 K then
      kap0 χ.1 K * (χ.2 m₁ * conj (χ.2 m₂)) *
        ∑ r ∈ Icc 1 B, if (∀ p, p.Prime → p ∣ r → p ∣ k) ∧ k * r ∣ m₁ - m₂ then
          (if ((χ.1 * r : ℕ) : ℝ) ≤ Y then (1 : ℂ) else 0) else 0
    else 0 with hΦ
  -- the left side
  have hL : aSmall Q Y k x y = ∑ χ ∈ allPrim B, Φ χ := by
    unfold aSmall moduliW
    have e1 : ∀ χ ∈ allPrim ⌊2 * Q⌋₊, ∀ r ∈ Icc 1 ⌊2 * Q⌋₊,
        (if smallCond Y k r χ x y then
          kap0 χ.1 (k * (x.1 * x.2 * y.1 * y.2)) *
            ((χ.2 x.1 * conj (χ.2 x.2)) * conj (χ.2 y.1 * conj (χ.2 y.2))) else 0) =
        if ((χ.1 * r : ℕ) : ℝ) ≤ Y ∧ (∀ p, p.Prime → p ∣ r → p ∣ k) ∧ Nat.Coprime χ.1 K ∧
            k * r ∣ m₁ - m₂ then kap0 χ.1 K * (χ.2 m₁ * conj (χ.2 m₂)) else 0 := by
      intro χ _ r hr
      exact aSmall_term_eq hx hy hlt hk hxk χ (by rw [mem_Icc] at hr; omega)
    rw [sum_congr rfl fun χ hχ ↦ sum_congr rfl fun r hr ↦ e1 χ hχ r hr]
    -- extend the ranges to `B`
    have hsmall : ∀ χ : Σ j : ℕ, DirichletCharacter ℂ j, ∀ r : ℕ, 1 ≤ χ.1 → 1 ≤ r →
        ((χ.1 * r : ℕ) : ℝ) ≤ Y → χ.1 ≤ ⌊2 * Q⌋₊ ∧ r ≤ ⌊2 * Q⌋₊ := by
      intro χ r hc hr h
      have hc' : (1 : ℝ) ≤ χ.1 := by exact_mod_cast hc
      have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
      push_cast at h
      constructor <;> refine Nat.le_floor ?_ <;> nlinarith
    have hsub1 : allPrim ⌊2 * Q⌋₊ ⊆ allPrim B := by
      intro χ hχ; rw [mem_allPrim] at hχ ⊢; exact ⟨⟨hχ.1.1, hχ.1.2.trans hB⟩, hχ.2⟩
    rw [sum_subset hsub1]
    · refine sum_congr rfl fun χ hχ ↦ ?_
      have hc1 := ((mem_allPrim.1 hχ).1).1
      rw [sum_subset (Icc_subset_Icc_right hB)]
      · rw [hΦ]
        simp only
        split_ifs with hC
        · rw [mul_sum]
          refine sum_congr rfl fun r _ ↦ ?_
          by_cases hA : ((χ.1 * r : ℕ) : ℝ) ≤ Y
          · by_cases hS : (∀ p, p.Prime → p ∣ r → p ∣ k) ∧ k * r ∣ m₁ - m₂
            · rw [if_pos (And.intro hA (And.intro hS.1 (And.intro hC hS.2))), if_pos hS, if_pos hA,
                mul_one]
            · rw [if_neg (fun h ↦ hS (And.intro h.2.1 h.2.2.2)), if_neg hS, mul_zero]
          · rw [if_neg (fun h ↦ hA h.1), if_neg hA]; simp
        · refine sum_eq_zero fun r _ ↦ ?_
          rw [if_neg (fun h ↦ hC h.2.2.1)]
      · intro r hr hr'
        rw [if_neg]
        intro h
        rw [mem_Icc] at hr hr'
        exact hr' ⟨hr.1, (hsmall χ r hc1 hr.1 h.1).2⟩
    · intro χ hχ hχ'
      refine sum_eq_zero fun r hr ↦ ?_
      rw [if_neg]
      intro h
      rw [mem_allPrim] at hχ hχ'
      rw [mem_Icc] at hr
      exact hχ' ⟨⟨hχ.1.1, (hsmall χ r hχ.1.1 hr.1 h.1).1⟩, hχ.2⟩
  -- the right side
  have hR : wGen B k G m₁ m₂ (fun d r₀ c ↦ if ((c * (d * r₀) : ℕ) : ℝ) ≤ Y then 1 else 0) =
      ∑ χ ∈ allPrim B, Φ χ := by
    unfold wGen
    simp only [mul_sum]
    conv_lhs => enter [2, d]; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun χ _ ↦ ?_
    rw [hΦ]
    simp only
    split_ifs with hC
    · rw [← sum_moebius_smooth_kg hk hG.ne' hD0 hgk hDB', mul_sum]
      refine sum_congr rfl fun d hd ↦ ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun r₀ hr₀ ↦ ?_
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
      have hr0 : r₀ ≠ 0 := by rw [mem_Icc] at hr₀; omega
      rw [indC_eq_dvd hcm hm (mul_ne_zero (mul_ne_zero hd0 hk) hr0)]
      by_cases hS : ∀ p, p.Prime → p ∣ r₀ → p ∣ k * G
      · by_cases hdv : d * k * r₀ ∣ m₁ - m₂
        · rw [if_pos (And.intro hS hC), if_pos hdv, if_pos (And.intro hS hdv)]
          ring
        · rw [if_pos (And.intro hS hC), if_neg hdv,
            if_neg (show ¬((∀ p, p.Prime → p ∣ r₀ → p ∣ k * G) ∧ d * k * r₀ ∣ m₁ - m₂) from
              fun h ↦ hdv h.2)]
          ring
      · rw [if_neg (fun h ↦ hS h.1),
          if_neg (show ¬((∀ p, p.Prime → p ∣ r₀ → p ∣ k * G) ∧ d * k * r₀ ∣ m₁ - m₂) from
            fun h ↦ hS h.1)]
        ring
    · refine sum_eq_zero fun d _ ↦ sum_eq_zero fun r₀ _ ↦ ?_
      rw [if_neg (fun h ↦ hC h.2), mul_zero]
  rw [hL, hR]
