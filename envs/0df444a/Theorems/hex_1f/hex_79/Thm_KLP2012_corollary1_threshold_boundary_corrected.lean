-- Prove2me | Theorems.hex_1f.hex_79.Thm_KLP2012_corollary1_threshold_boundary_corrected
-- name    : KLP2012.corollary1_threshold_boundary_corrected
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:14:00.209859+00:00
-- url     : https://prove2.me/theorems/1f798649-22d1-5dc5-86fa-da2987f9cdca
-- title:
--   Corollary 1: complete characterisation of the optimal threshold, including the zero boundary
-- statement:
--   The unique optimal threshold satisfies b* ≤ a*, strictly when a*>0; at a*=0 both thresholds are zero. The three explicit criteria for positivity are unchanged.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363; zero-boundary correction to the strict threshold inequality.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.corollary1_threshold_boundary_corrected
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
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a) :
    IsGreatest (bMinimizers Wtilde W q δ φ) (bStar Wtilde W q δ φ) ∧
      bStar Wtilde W q δ φ ≤ a ∧
      (0 < a → bStar Wtilde W q δ φ < a) ∧
      (bStar Wtilde W q δ φ > 0 ↔
        ((0 < X.σ ∧ φ < 2*δ/X.σ ^ 2) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) < ⊤ ∧
           φ < δ*((X.ν (Iio (0 : ℝ))).toReal+q) /
             (X.drift*(X.drift-δ))) ∨
         (X.σ = 0 ∧ X.ν (Iio (0 : ℝ)) = ⊤))) := by sorry
