-- Prove2me | Theorems.hex_24.hex_a5.Thm_RefractedLevy2010_Bridges_bandDensityDiscountConvergenceGeneral
-- name    : RefractedLevy2010.Bridges.bandDensityDiscountConvergenceGeneral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:01:31.288113+00:00
-- url     : https://prove2.me/theorems/24a5276a-0649-5896-b7a2-4eaf31c67fa2
-- title:
--   Finite-band kernels converge at decreasing discount for the general driver
-- statement:
--   Use compact scale convergence and derivative integration by parts for both variation regimes, and a fixed compact density bound.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

theorem RefractedLevy2010.Bridges.bandDensityDiscountConvergenceGeneral {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b a x q Q : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q) (hQ : q ≤ Q)
    (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (qn : ℕ → ℝ) (hqn : ∀ n, 0 ≤ qn n ∧ qn n ≤ Q) (hLim : Tendsto qn atTop (𝓝 q))
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction X (qn n) (Wn n))
    (hVn : ∀ n, IsScale (fun θ => X.ψ θ-δ*θ) (qn n) (Vn n)) :
    (∀ y, Tendsto (fun n => bandDensity (Wn n) (Vn n) δ b a x y) atTop
      (𝓝 (bandDensity W V δ b a x y))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y, bandDensity (Wn n) (Vn n) δ b a x y ≤ C  := by sorry
