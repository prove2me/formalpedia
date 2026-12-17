-- Prove2me | Theorems.hex_0e.hex_cb.Thm_Young_Hybrid_integrable_pair
-- name    : Young.Hybrid.integrable_pair
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:26.011761+00:00
-- url     : https://prove2.me/theorems/0ecb88b8-d793-548f-b5fc-7b711cf2d0a5
-- title:
--   Lemma integrable_pair (module BilCalc)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem integrable_pair {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ} (h₁ : BetaOK β₁) (h₂ : BetaOK β₂)
--       {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (j₁ : ι₁) (j₂ : ι₂) (t₁ : ℝ)
--       (hK : Continuous fun t₂ ↦ K j₁ t₁ j₂ t₂) :
--       Integrable fun t₂ ↦ conj (β₁ j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂
--   ```
--
--   It is used in the proofs of `Young.Hybrid.bilBound_tsum`, `Young.Hybrid.bilForm_tsum`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L103-L110

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

theorem Young.Hybrid.integrable_pair {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ} (h₁ : BetaOK β₁) (h₂ : BetaOK β₂)
    {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (j₁ : ι₁) (j₂ : ι₂) (t₁ : ℝ)
    (hK : Continuous fun t₂ ↦ K j₁ t₁ j₂ t₂) :
    Integrable fun t₂ ↦ conj (β₁ j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂ := by sorry
