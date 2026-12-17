-- Prove2me | solution 1 for Young.Hybrid.bilBound_smul
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:33.399319+00:00
-- url     : https://prove2.me/submissions/7fe89bd5-8f82-4e89-bb61-f64d1d8d9dc9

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

theorem solution {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} {B : ℝ} (z : ℂ) (h : BilBound J₁ J₂ S₁ S₂ K B) :
    BilBound J₁ J₂ S₁ S₂ (fun j₁ t₁ j₂ t₂ ↦ z * K j₁ t₁ j₂ t₂) (‖z‖ * B) := by
  intro β₁ β₂ h₁' h₂'
  have h₁ := h₁'.1
  have h₂ := h₂'.1
  have e : bilForm J₁ J₂ (fun j₁ t₁ j₂ t₂ ↦ z * K j₁ t₁ j₂ t₂) β₁ β₂ = z * bilForm J₁ J₂ K β₁ β₂ := by
    unfold bilForm
    rw [mul_sum]
    refine sum_congr rfl fun j₁ _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j₂ _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ ↦ ?_)
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ by simp only; ring)
  rw [e, norm_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
  have := h β₁ β₂ h₁' h₂'
  linarith
