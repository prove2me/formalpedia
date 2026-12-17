-- Prove2me | Theorems.hex_29.hex_88.Thm_Young_Hybrid_integral_pair_swap
-- name    : Young.Hybrid.integral_pair_swap
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:09.93017+00:00
-- url     : https://prove2.me/theorems/2988b8eb-593f-513b-97c5-bd5308a4105d
-- title:
--   Fubini for one term of bilForm with a kernel given by an integral
-- statement:
--   Fubini for one term of $bilForm$ with a kernel given by an integral.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L341-L386

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

theorem Young.Hybrid.integral_pair_swap {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ} (h₁ : BetaOK β₁) (h₂ : BetaOK β₂)
    (Ky : ℝ → ι₁ → ℝ → ι₂ → ℝ → ℂ) (j₁ : ι₁) (j₂ : ι₂)
    (hc : Continuous fun p : ℝ × ℝ × ℝ ↦ Ky p.1 j₁ p.2.1 j₂ p.2.2) {G : ℝ → ℝ}
    (hG : Integrable G) (hb : ∀ y t₁ t₂, ‖Ky y j₁ t₁ j₂ t₂‖ ≤ G y) :
    Integrable (fun p : ℝ × (ℝ × ℝ) ↦ conj (β₁ j₁ p.2.1) * β₂ j₂ p.2.2 * Ky p.1 j₁ p.2.1 j₂ p.2.2)
        (volume.prod (volume.prod volume)) ∧
      Integrable (fun y ↦ ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Ky y j₁ t₁ j₂ t₂) ∧
      ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * ∫ y, Ky y j₁ t₁ j₂ t₂ =
        ∫ y, ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Ky y j₁ t₁ j₂ t₂ := by sorry
