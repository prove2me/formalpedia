-- Prove2me | solution 1 for Young.Hybrid.exists_Om_total_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:50:56.990694+00:00
-- url     : https://prove2.me/submissions/9874f8eb-41bf-443e-adc6-2d73735c48a4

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
import Theorems.hex_9b.hex_a2.Thm_Young_Hybrid_boxSupp_redCoeff
import Theorems.hex_31.hex_0c.Thm_Young_Hybrid_exists_Om_form_le
import Theorems.hex_17.hex_f1.Thm_Young_Hybrid_exists_glue_le
import Theorems.hex_2f.hex_4f.Thm_Young_Hybrid_mem_pairs_iff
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
/-- **The `Ω` sum in the original coordinates.** -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 2 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q Y : ℝ) (k J : ℕ) (J₀ : ℕ → ℕ), 0 < Q → 1 ≤ Y → 1 ≤ k → (∀ g, J₀ g ≤ J) →
    ∀ (N : ℝ) (α : ℕ × ℕ → ℂ) (B : ℕ) (D₀ Kc N₁ N₂ : ℝ), 1 ≤ N → 0 < N₁ → 0 < N₂ →
    BoxSupp α N₁ N₂ → ⌊Y⌋₊ ≤ B → 0 ≤ D₀ →
    4 * Y ^ 2 * k * T * (T * k * Q * Y / (N₁ * N₂) + 7) ≤ Kc →
    (∀ (X R U C : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ C → 1 ≤ ℓ →
      X * R ^ 2 * ℓ * U ≤ Kc → X ≤ C → YoungBound allΘ R ℓ U (N / C) (D₀ / X)) →
    ‖∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
        ROm w Q T Y k B J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
          (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
          (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)‖ ≤
      ((Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) + 2 : ℕ) : ℝ) * ((J + 2 : ℕ) : ℝ) *
        (C * Bw * (Y * k * N) ^ (10 * ε) * (D₀ / (k * Y)) *
          max 1 (Y * T * k * Q / (4 * (N₁ * N₂)))) * N ^ ε * ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hOm⟩ := exists_Om_form_le hε hε1
  obtain ⟨Cg, hCg, hglue⟩ := exists_glue_le hε
  refine ⟨C₁ * Cg, by positivity, ?_⟩
  intro w T Bw hT hB Q Y k J J₀ hQ hY hk hJ N α B D₀ Kc N₁ N₂ hN hN₁ hN₂ hα hYB hD₀ hKc hΔ
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hY0 : (0 : ℝ) < Y := by linarith
  set W₀ : ℝ := max 1 (Y * T * k * Q / (4 * (N₁ * N₂))) with hW₀
  set Lc : ℝ := ((Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) + 2 : ℕ) : ℝ) with hLc
  set F : ℝ := Lc * ((J + 2 : ℕ) : ℝ) * (C₁ * Bw * (Y * k * N) ^ (10 * ε) * (D₀ / (k * Y)) * W₀) with hF
  have hF0 : 0 ≤ F := by
    have : (0 : ℝ) ≤ Y * k * N := by positivity
    positivity
  have h := hglue N α (ROm w Q T Y k B J₀) F (by linarith) hF0 fun g₁ hg₁ g₂ hg₂ e₁ e₂ ↦ by
    have hg₁1 : 1 ≤ g₁ := (mem_Icc.1 hg₁).1
    have hg₂1 : 1 ≤ g₂ := (mem_Icc.1 hg₂).1
    have hg1 : 1 ≤ g₁ * g₂ := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hg' : (1 : ℝ) ≤ ((g₁ * g₂ : ℕ) : ℝ) := by exact_mod_cast hg1
    have hgpos : (0 : ℝ) < (g₁ : ℝ) * g₂ := by positivity
    by_cases hN' : 1 ≤ N / (g₁ * g₂)
    swap
    · have hempty : pairs (N / (g₁ * g₂)) = ∅ := by
        refine eq_empty_of_forall_notMem fun u hu ↦ hN' ?_
        obtain ⟨-, -, -, -, h2⟩ := mem_pairs_iff.1 hu
        have : (1 : ℝ) ≤ ((u.1 * u.2 : ℕ) : ℝ) := by
          obtain ⟨⟨a, -⟩, ⟨b, -⟩, -⟩ := mem_pairs_iff.1 hu
          exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
        linarith
      simp [hempty]
    have hg₁0 : g₁ ≠ 0 := by omega
    have hg₂0 : g₂ ≠ 0 := by omega
    have hbox := boxSupp_redCoeff (N := N) hα hg₁0 hg₂0 e₁ e₂
    have hgn : ((g₁ * g₂ : ℕ) : ℝ) * (N₁ / g₁ * (N₂ / g₂)) = N₁ * N₂ := by
      push_cast; field_simp
    have hKc' : 4 * Y ^ 2 * k * T * (T * k * Q * Y / (((g₁ * g₂ : ℕ) : ℝ) * (N₁ / g₁ * (N₂ / g₂))) + 7)
        ≤ Kc := by rw [hgn]; exact hKc
    have hb := hOm w T Bw hT hB Q Y k (g₁ * g₂) J₀ hQ hY hk hg1 (N / (g₁ * g₂))
      (redCoeff N α g₁ g₂ e₁ e₂) B D₀ Kc (N₁ / g₁) (N₂ / g₂) hN' (by positivity) (by positivity)
      hbox hYB hD₀ hKc' fun X R U ℓ h1 h2 h3 h4 h5 h6 ↦ by
        have := hΔ X R U ((g₁ * g₂ : ℕ) : ℝ) ℓ h1 h2 h3 hg' h4 h6 h5
        push_cast at this ⊢
        exact this
    have e : Y * ((k : ℝ)) * ((g₁ * g₂ : ℕ) : ℝ) * (N / (g₁ * g₂)) = Y * k * N := by
      push_cast; field_simp
    have e2 : 4 * ((g₁ * g₂ : ℕ) : ℝ) * (N₁ / g₁ * (N₂ / g₂)) = 4 * (N₁ * N₂) := by
      rw [mul_assoc, hgn]
    rw [e, e2] at hb
    refine hb.trans ?_
    have hcl : ((Nat.clog 2 (⌊N / (g₁ * g₂)⌋₊ * ⌊N / (g₁ * g₂)⌋₊) + 2 : ℕ) : ℝ) ≤ Lc := by
      rw [hLc]
      have hfl : ⌊N / (g₁ * g₂)⌋₊ ≤ ⌊N⌋₊ :=
        Nat.floor_mono (div_le_self (by linarith) (by
          have : (1 : ℝ) ≤ (g₁ : ℝ) * g₂ := by exact_mod_cast hg1
          exact this))
      exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.mul_le_mul hfl hfl)) 2
    have hJ' : ((J₀ (g₁ * g₂) + 2 : ℕ) : ℝ) ≤ ((J + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (hJ _) 2
    have h0 : 0 ≤ C₁ * Bw * (Y * k * N) ^ (10 * ε) * (D₀ / (k * Y)) * W₀ *
        ∑ u ∈ pairs (N / (g₁ * g₂)), ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2 := by
      have : (0 : ℝ) ≤ Y * k * N := by positivity
      positivity
    calc _ ≤ Lc * ((J + 2 : ℕ) : ℝ) * (C₁ * Bw * (Y * k * N) ^ (10 * ε) * (D₀ / (k * Y)) * W₀ *
          ∑ u ∈ pairs (N / (g₁ * g₂)), ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2) := by gcongr
      _ = F * ∑ u ∈ pairs (N / (g₁ * g₂)), ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2 := by rw [hF]; ring
  refine h.trans (le_of_eq ?_)
  rw [hF]; ring
