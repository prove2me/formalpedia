-- Prove2me | solution 1 for Young.Hybrid.integrable_outer_pair
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:34.627818+00:00
-- url     : https://prove2.me/submissions/81941010-0589-4108-8a69-ac5458c3012e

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





theorem hasCompactSupport_prod_mul {f g : ℝ → ℂ} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) : HasCompactSupport fun p : ℝ × ℝ ↦ f p.1 * g p.2 := by
  refine HasCompactSupport.intro (hf.isCompact.prod hg.isCompact) fun p hp ↦ ?_
  rw [Set.mem_prod, not_and_or] at hp
  rcases hp with h | h
  · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]









































end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

theorem solution {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ} (h₁ : BetaOK β₁) (h₂ : BetaOK β₂)
    {L : ι₁ → ℝ → ι₂ → ℝ → ℂ} (hL : KCont L) (j₁ : ι₁) (j₂ : ι₂) :
    Integrable fun t₁ ↦ ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * L j₁ t₁ j₂ t₂ := by
  have hcont : Continuous fun p : ℝ × ℝ ↦ conj (β₁ j₁ p.1) * β₂ j₂ p.2 * L j₁ p.1 j₂ p.2 :=
    ((Complex.continuous_conj.comp ((h₁ j₁).1.comp continuous_fst)).mul
      ((h₂ j₂).1.comp continuous_snd)).mul (hL j₁ j₂)
  have hsupp : HasCompactSupport fun p : ℝ × ℝ ↦
      conj (β₁ j₁ p.1) * β₂ j₂ p.2 * L j₁ p.1 j₂ p.2 :=
    (hasCompactSupport_prod_mul ((h₁ j₁).2.comp_left (g := conj) (map_zero _)) (h₂ j₂).2).mul_right
  have hint : Integrable (fun p : ℝ × ℝ ↦ conj (β₁ j₁ p.1) * β₂ j₂ p.2 * L j₁ p.1 j₂ p.2)
      (volume.prod volume) := hcont.integrable_of_hasCompactSupport hsupp
  exact hint.integral_prod_left
