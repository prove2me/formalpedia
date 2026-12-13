-- Prove2me | Theorems.hex_34.hex_c3.Thm_RefractedLevy2010_Bridges_smallRootTailLimits
-- name    : RefractedLevy2010.Bridges.smallRootTailLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:45:11.514932+00:00
-- url     : https://prove2.me/theorems/34c3483e-e044-5e49-820b-ef383946f5f8
-- title:
--   The two discounted scale tails at the vanishing shifted root
-- statement:
--   Integrate the derivative by parts and use the exact Laplace transform at the shifted root and compact scale convergence.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 650000

theorem RefractedLevy2010.Bridges.smallRootTailLimits {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (δ : ℝ) (hδ : 0 < δ) (qn rn : ℕ → ℝ) (hqn : ∀ n, 0 ≤ qn n)
    (hr : ∀ n, 0 < rn n) (hr0 : Tendsto rn atTop (𝓝 0))
    (hEq : ∀ n, X.ψ (rn n)-qn n = δ*rn n)
    (W : ℝ → ℝ) (Wn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction X (qn n) (Wn n))
    (hWpt : ∀ y, Tendsto (fun n => Wn n y) atTop (𝓝 (W y))) :
    ∀ b ≥ 0,
      Tendsto (fun n => rn n*tailLaplace (Wn n) (rn n) b) atTop (𝓝 δ⁻¹) ∧
      Tendsto (fun n => tailLaplace (deriv (Wn n)) (rn n) b) atTop (𝓝 (δ⁻¹-W b))  := by sorry
