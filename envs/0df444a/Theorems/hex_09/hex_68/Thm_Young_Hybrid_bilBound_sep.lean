-- Prove2me | Theorems.hex_09.hex_68.Thm_Young_Hybrid_bilBound_sep
-- name    : Young.Hybrid.bilBound_sep
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:19.228787+00:00
-- url     : https://prove2.me/theorems/0968e921-d80d-52b8-844a-aad58a606c1d
-- title:
--   The separated kernel bound
-- statement:
--   **The separated kernel bound.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SepCore`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SepCore.lean#L40-L175

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_f9.hex_77.Def_Young_Hybrid_SepCore
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate FourierTransform
open Young
open Young.Hybrid
variable {ι₁ ι₂ : Type*} {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

theorem Young.Hybrid.bilBound_sep {α κ : Type*} [Countable α] (F : ℝ → ℂ) (hF : Integrable F)
    (hFc : Continuous F) (e : α → ℂ) {E : α → ℝ} (hE : Summable E) (he : ∀ d, ‖e d‖ ≤ E d)
    (ρ₁ : α → ι₁ → ℝ → ℂ) (ρ₂ : α → ι₂ → ℝ → ℂ) (hρ₁ : ∀ d j, Continuous (ρ₁ d j))
    (hρ₂ : ∀ d j, Continuous (ρ₂ d j)) (hρ₁1 : ∀ d j t, ‖ρ₁ d j t‖ ≤ 1)
    (hρ₂1 : ∀ d j t, ‖ρ₂ d j t‖ ≤ 1) (P : Finset κ) (f : κ → ℂ) {Fc : ℝ} (hFc0 : 0 ≤ Fc)
    (hf : ∀ c ∈ P, ‖f c‖ ≤ Fc) {Λ₁ : ι₁ → ℝ → κ → ℂ} {Λ₂ : ι₂ → ℝ → κ → ℂ}
    (hΛ₁ : ∀ j c, Continuous fun t ↦ Λ₁ j t c) (hΛ₂ : ∀ j c, Continuous fun t ↦ Λ₂ j t c)
    (hΛ₁1 : ∀ j t c, ‖Λ₁ j t c‖ ≤ 1) (hΛ₂1 : ∀ j t c, ‖Λ₂ j t c‖ ≤ 1) {D₁ D₂ : ℝ}
    (s₁ : SideSieve J₁ S₁ Λ₁ P D₁) (s₂ : SideSieve J₂ S₂ Λ₂ P D₂) :
    BilBound J₁ J₂ S₁ S₂ (fun j₁ t₁ j₂ t₂ ↦
        (∫ v, 𝐞 (inner ℝ v (t₂ - t₁)) • F v) *
          ∑' d, e d * (conj (ρ₁ d j₁ t₁) * ρ₂ d j₂ t₂) *
            ∑ c ∈ P, f c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c))
      ((∫ v, ‖F v‖) * (∑' d, E d) * (Fc * Real.sqrt D₁ * Real.sqrt D₂)) := by sorry
