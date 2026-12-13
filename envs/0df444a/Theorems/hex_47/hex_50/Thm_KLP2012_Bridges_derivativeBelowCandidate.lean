-- Prove2me | Theorems.hex_47.hex_50.Thm_KLP2012_Bridges_derivativeBelowCandidate
-- name    : KLP2012.Bridges.derivativeBelowCandidate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:05:34.044899+00:00
-- url     : https://prove2.me/theorems/4750e318-0954-5009-a53d-7132058e61b1
-- title:
--   Below a positive fitted threshold the payout slope is at least one
-- statement:
--   The candidate equals the normalized original scale to the left, so its ordinary derivative agrees also at the threshold. The scale derivative decreases to the classical minimizer, and fit normalizes the payout slope to one at the threshold.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
open scoped ContDiff

theorem KLP2012.Bridges.derivativeBelowCandidate
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (b : ℝ) (hb : IsGreatest (bMinimizers Wtilde W q δ φ) b) :
    ∀ x, 0<x → x≤b → 1≤deriv (refractionValue Wtilde W q δ φ b) x  := by sorry
