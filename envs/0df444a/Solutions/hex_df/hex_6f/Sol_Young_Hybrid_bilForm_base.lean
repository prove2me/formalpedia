-- Prove2me | solution 1 for Young.Hybrid.bilForm_base
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:34.043475+00:00
-- url     : https://prove2.me/submissions/00b67c25-fcf2-462f-b119-08a0a5db248a

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

/-!
# A calculus of bilinear bounds (Theorem 1.5, stage E2)

For finite index sets `J₁, J₂` and a kernel `K(j₁, t₁, j₂, t₂)`, `BilBound J₁ J₂ S₁ S₂ K B` says
`|Σ_{j₁, j₂} ∫∫ \bar β₁(j₁, t₁) β₂(j₂, t₂) K(j₁, t₁, j₂, t₂)| ≤ B ‖β₁‖ ‖β₂‖` for all continuous,
compactly supported `β₁, β₂`. The error terms of the functional-equation side are built from a base
kernel `Σ_c f(c) \bar Λ₁ Λ₂` (bounded by the large sieve, `bilBound_base`) by multiplying with side
factors (`bilBound_side`), finite sums, sums over `d` (`bilBound_tsum`) and integrals
(`bilBound_integral`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι ι₁ ι₂ : Type*}

























variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}















































end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

theorem solution {κ : Type*} (P : Finset κ) (f : κ → ℂ) {Λ₁ : ι₁ → ℝ → κ → ℂ}
    {Λ₂ : ι₂ → ℝ → κ → ℂ} (hΛ₁ : ∀ j c, Continuous fun t ↦ Λ₁ j t c)
    (hΛ₂ : ∀ j c, Continuous fun t ↦ Λ₂ j t c) {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ}
    (h₁ : BetaOK β₁) (h₂ : BetaOK β₂) :
    bilForm J₁ J₂ (fun j₁ t₁ j₂ t₂ ↦ ∑ c ∈ P, f c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c)) β₁ β₂ =
      ∑ c ∈ P, f c * (conj (sideSum J₁ β₁ Λ₁ c) * sideSum J₂ β₂ Λ₂ c) := by
  have i₁ : ∀ j c, Integrable fun t ↦ β₁ j t * Λ₁ j t c := fun j c ↦
    ((h₁ j).1.mul (hΛ₁ j c)).integrable_of_hasCompactSupport (h₁ j).2.mul_right
  have i₂ : ∀ j c, Integrable fun t ↦ β₂ j t * Λ₂ j t c := fun j c ↦
    ((h₂ j).1.mul (hΛ₂ j c)).integrable_of_hasCompactSupport (h₂ j).2.mul_right
  have step : ∀ j₁ j₂, ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ *
      ∑ c ∈ P, f c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c) =
      ∑ c ∈ P, f c * (conj (∫ t, β₁ j₁ t * Λ₁ j₁ t c) * ∫ t, β₂ j₂ t * Λ₂ j₂ t c) := by
    intro j₁ j₂
    have inner : ∀ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ *
        ∑ c ∈ P, f c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c) =
        ∑ c ∈ P, f c * conj (β₁ j₁ t₁ * Λ₁ j₁ t₁ c) * ∫ t, β₂ j₂ t * Λ₂ j₂ t c := by
      intro t₁
      calc _ = ∫ t₂, ∑ c ∈ P, f c * conj (β₁ j₁ t₁ * Λ₁ j₁ t₁ c) * (β₂ j₂ t₂ * Λ₂ j₂ t₂ c) :=
            integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ by
              simp only [mul_sum, map_mul]
              exact sum_congr rfl fun c _ ↦ by ring)
        _ = _ := by
          rw [integral_finsetSum _ fun c _ ↦ (i₂ j₂ c).const_mul _]
          exact sum_congr rfl fun c _ ↦ integral_const_mul _ _
    simp_rw [inner]
    rw [integral_finsetSum _ fun c _ ↦ ?_]
    · refine sum_congr rfl fun c _ ↦ ?_
      rw [integral_mul_const, integral_const_mul, integral_conj]; ring
    · have hc : Continuous fun t ↦ conj (β₁ j₁ t * Λ₁ j₁ t c) :=
        Complex.continuous_conj.comp ((h₁ j₁).1.mul (hΛ₁ j₁ c))
      have hi : Integrable fun t ↦ conj (β₁ j₁ t * Λ₁ j₁ t c) :=
        hc.integrable_of_hasCompactSupport
          ((h₁ j₁).2.mono fun t ht h0 ↦ ht (by simp only [h0, zero_mul, map_zero]))
      exact (hi.const_mul (f c)).mul_const _
  unfold bilForm sideSum
  simp_rw [step]
  have e : ∀ c ∈ P, f c * (conj (∑ j ∈ J₁, ∫ t, β₁ j t * Λ₁ j t c) *
      ∑ j ∈ J₂, ∫ t, β₂ j t * Λ₂ j t c) = ∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂,
        f c * (conj (∫ t, β₁ j₁ t * Λ₁ j₁ t c) * ∫ t, β₂ j₂ t * Λ₂ j₂ t c) := by
    intro c _
    rw [map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun j₁ _ ↦ ?_
    rw [mul_sum, mul_sum]
  rw [sum_congr rfl e]
  exact (sum_comm.trans (sum_congr rfl fun j₁ _ ↦ sum_comm)).symm
