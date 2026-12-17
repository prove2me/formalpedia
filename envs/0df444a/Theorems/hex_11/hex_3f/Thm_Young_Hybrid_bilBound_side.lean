-- Prove2me | Theorems.hex_11.hex_3f.Thm_Young_Hybrid_bilBound_side
-- name    : Young.Hybrid.bilBound_side
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:17:51.245486+00:00
-- url     : https://prove2.me/theorems/113ffd87-b47a-5b7f-8617-a2e072500a41
-- title:
--   Side factors
-- statement:
--   **Side factors**: $\bar \rho _1(j_1, t_1) \rho _2(j_2, t_2) K$ with $|\rho _i| \le  R_i$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L209-L247

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

theorem Young.Hybrid.bilBound_side {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} {B : ℝ} (h : BilBound J₁ J₂ S₁ S₂ K B) (hB : 0 ≤ B)
    {ρ₁ : ι₁ → ℝ → ℂ} {ρ₂ : ι₂ → ℝ → ℂ} (hc₁ : ∀ j, Continuous (ρ₁ j))
    (hc₂ : ∀ j, Continuous (ρ₂ j)) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hρ₁ : ∀ j t, ‖ρ₁ j t‖ ≤ R₁) (hρ₂ : ∀ j t, ‖ρ₂ j t‖ ≤ R₂) {T₁ T₂ : Set ℝ}
    (hS₁ : ∀ j t, t ∉ S₁ → t ∈ T₁ → ρ₁ j t = 0) (hS₂ : ∀ j t, t ∉ S₂ → t ∈ T₂ → ρ₂ j t = 0) :
    BilBound J₁ J₂ T₁ T₂ (fun j₁ t₁ j₂ t₂ ↦ conj (ρ₁ j₁ t₁) * ρ₂ j₂ t₂ * K j₁ t₁ j₂ t₂)
      (R₁ * R₂ * B) := by sorry
