-- Prove2me | Theorems.hex_38.hex_58.Thm_Young_Hybrid_bilBound_integral
-- name    : Young.Hybrid.bilBound_integral
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:01.217851+00:00
-- url     : https://prove2.me/theorems/38585422-cc55-59a1-81cf-1e98337ec1ed
-- title:
--   Integral layer (bilBound_integral)
-- statement:
--   **Integral layer**: a kernel $K = \int  K_y dy$ with $BilBound (K_y) (B y)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L388-L410

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

theorem Young.Hybrid.bilBound_integral (Ky : ℝ → ι₁ → ℝ → ι₂ → ℝ → ℂ) {K : ι₁ → ℝ → ι₂ → ℝ → ℂ}
    (hK : ∀ j₁ t₁ j₂ t₂, K j₁ t₁ j₂ t₂ = ∫ y, Ky y j₁ t₁ j₂ t₂)
    (hc : ∀ j₁ j₂, Continuous fun p : ℝ × ℝ × ℝ ↦ Ky p.1 j₁ p.2.1 j₂ p.2.2) {G : ℝ → ℝ}
    (hG : Integrable G) (hb : ∀ y j₁ t₁ j₂ t₂, ‖Ky y j₁ t₁ j₂ t₂‖ ≤ G y) {B : ℝ → ℝ}
    (hB : Integrable B) (h : ∀ y, BilBound J₁ J₂ S₁ S₂ (Ky y) (B y)) :
    BilBound J₁ J₂ S₁ S₂ K (∫ y, B y) := by sorry
