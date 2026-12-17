-- Prove2me | solution 1 for Young.Hybrid.norm_pieceP_far
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:08:30.846581+00:00
-- url     : https://prove2.me/submissions/28bf7641-5522-4c61-a684-7f742e039873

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
import Theorems.hex_ee.hex_a8.Thm_Young_Hybrid_abs_omega0_le
import Theorems.hex_70.hex_81.Thm_Young_Hybrid_norm_sum_far_le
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










theorem pieceP_eq_term (w : YWeight) (Q T ε : ℝ) (k g d r₀ : ℕ) (A : ℕ × ℕ → ℂ) (N : ℝ)
    (B₀ i j : ℕ) (t : ℝ) :
    pieceP w Q T ε k g d r₀ A N B₀ i j t =
      ∑ x ∈ allPrim B₀, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        A u * conj (A v) *
          ((if v.1 * u.2 < u.1 * v.2 then
              wHat w T (Real.log ((u.1 * v.2 : ℕ) : ℝ) - Real.log ((v.1 * u.2 : ℕ) : ℝ)) else 0) *
            pieceTerm Q ε k g d r₀ j t x u v) * (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) :=
  rfl

theorem pieceTerm_eq_zero_of {Q ε : ℝ} {k g d r₀ j : ℕ} {t : ℝ} {x} {u v : ℕ × ℕ}
    (h : omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) = 0) :
    pieceTerm Q ε k g d r₀ j t x u v = 0 := by
  unfold pieceTerm; split_ifs <;> simp [h]











end Young.Hybrid



open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

/-- **Far pieces**: if every contributing pair has `|log(m₁/m₂)| > Lam`, the piece is small. -/
theorem solution (w : YWeight) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T ε : ℝ) (k g d r₀ : ℕ) (A : ℕ × ℕ → ℂ) (N : ℝ) (B₀ i j : ℕ)
      (t Lam Kt : ℝ), 0 < T → 0 < Lam → 0 ≤ Kt →
      (∀ x ∈ allPrim B₀, ∀ u ∈ pairs N, ∀ v ∈ pairs N, ‖pieceTerm Q ε k g d r₀ j t x u v‖ ≤ Kt) →
      (∀ u ∈ pairs N, ∀ v ∈ pairs N, A u ≠ 0 → A v ≠ 0 → v.1 * u.2 < u.1 * v.2 →
        omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) ≠ 0 →
        omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) ≠ 0 → Lam < |logRatio u v|) →
      ‖pieceP w Q T ε k g d r₀ A N B₀ i j t‖ ≤
        (#(allPrim B₀) * Kt) * (C * T / T ^ n / Lam ^ n) *
          (#(pairs N) * ∑ u ∈ pairs N, ‖A u‖ ^ 2) := by
  obtain ⟨C, hC, hb⟩ := norm_sum_far_le w n
  refine ⟨C, hC, fun Q T ε k g d r₀ A N B₀ i j t Lam Kt hT hLam hKt hterm hfar ↦ ?_⟩
  set c : ℕ × ℕ → ℕ × ℕ → ℂ := fun u v ↦ if u ∈ pairs N ∧ v ∈ pairs N ∧ v.1 * u.2 < u.1 * v.2 then
    ∑ x ∈ allPrim B₀, pieceTerm Q ε k g d r₀ j t x u v *
      (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) else 0 with hc
  have hcb : ∀ u v, ‖c u v‖ ≤ #(allPrim B₀) * Kt := by
    intro u v
    simp only [hc]
    split_ifs with huv
    · refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ x ∈ allPrim B₀, Kt := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc _ ≤ Kt * 1 := mul_le_mul (hterm x hx u huv.1 v huv.2.1) (abs_omega0_le _)
                  (abs_nonneg _) hKt
              _ = Kt := mul_one _
        _ = #(allPrim B₀) * Kt := by rw [Finset.sum_const, nsmul_eq_mul]
    · simpa using mul_nonneg (Nat.cast_nonneg _) hKt
  have heq : pieceP w Q T ε k g d r₀ A N B₀ i j t =
      ∑ u ∈ pairs N, ∑ v ∈ pairs N, if Lam < |logRatio u v| then
        c u v * A u * conj (A v) * wHat w T (logRatio u v) else 0 := by
    rw [pieceP_eq_term, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [hc]
    by_cases hlt : v.1 * u.2 < u.1 * v.2
    · simp only [hu, hv, hlt, true_and, if_true]
      split_ifs with hLm
      · rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        unfold logRatio; ring
      · refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases h1 : omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) = 0
        · rw [pieceTerm_eq_zero_of h1]; ring
        by_cases h2 : omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) = 0
        · rw [h2]; push_cast; ring
        by_cases hAu : A u = 0
        · rw [hAu]; ring
        by_cases hAv : A v = 0
        · rw [hAv]; simp
        exact absurd (hfar u hu v hv hAu hAv hlt h1 h2) hLm
    · simp [hlt]
  rw [heq]
  exact hb T Lam N _ A c hT hLam hcb
