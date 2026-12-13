-- Prove2me | Theorems.hex_31.hex_b7.Thm_KLP2012_Bridges_positiveCandidateDerivative
-- name    : KLP2012.Bridges.positiveCandidateDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:06:54.517688+00:00
-- url     : https://prove2.me/theorems/31b71529-3803-56fe-93be-fe78c383cbb6
-- title:
--   Above a positive fitted threshold the payout slope is at most one
-- statement:
--   For a strictly positive fitted threshold, prove that the candidate payout derivative cannot increase above one to the right. Rewrite the derivative using the absolutely convergent shifted-scale spectral mixture; its spectral score divided by the positive spectral variable is antitone. The right-boundary curvature has the correct sign by first-order fit and the decrease of the original scale derivative, and the single-crossing Laplace comparison propagates that sign to larger reserves.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363, derivative condition above positive threshold.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.positiveCandidateDerivative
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
    0<b → ∀ x>b,deriv (refractionValue Wtilde W q δ φ b) x≤1 := by sorry
