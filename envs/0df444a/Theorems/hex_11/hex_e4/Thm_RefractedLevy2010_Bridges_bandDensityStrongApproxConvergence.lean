-- Prove2me | Theorems.hex_11.hex_e4.Thm_RefractedLevy2010_Bridges_bandDensityStrongApproxConvergence
-- name    : RefractedLevy2010.Bridges.bandDensityStrongApproxConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:56:08.73704+00:00
-- url     : https://prove2.me/theorems/11e484c3-ae22-5844-8ed4-9af7248271c5
-- title:
--   Band kernels converge and stay bounded under strong bounded-variation approximation
-- statement:
--   Band kernels converge and stay bounded under strong bounded-variation approximation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

theorem RefractedLevy2010.Bridges.bandDensityStrongApproxConvergence {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b a x q : ℝ) (hδ : Standing X δ) (hq : 0 < q)
    (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) (Xn : ∀ n,SpectrallyNegativeLevy P (𝓕n n))
    (hA : StrongApprox X Xn δ)
    (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction (Xn n) q (Wn n))
    (hVn : ∀ n, IsScale (fun θ => (Xn n).ψ θ-δ*θ) q (Vn n)) :
    (∀ y, Tendsto (fun n => bandDensity (Wn n) (Vn n) δ b a x y) atTop
      (𝓝 (bandDensity W V δ b a x y))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y, bandDensity (Wn n) (Vn n) δ b a x y ≤ C  := by sorry
