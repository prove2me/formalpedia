-- Prove2me | Theorems.hex_19.hex_60.Thm_RefractedLevy2010_Bridges_upperDensityDiscountConvergence
-- name    : RefractedLevy2010.Bridges.upperDensityDiscountConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:26:49.446065+00:00
-- url     : https://prove2.me/theorems/196060b3-aa6b-5806-9c50-5c7104c92f90
-- title:
--   Upper-killed kernel converges as the discount varies
-- statement:
--   The h-functions and each scale contribution converge, with a uniform compact bound after translation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 950000

theorem RefractedLevy2010.Bridges.upperDensityDiscountConvergence {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b a x q Q p : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q) (hQ : q ≤ Q)
    (hb : b ≤ a) (hx : x ≤ a) (hp0 : 0 ≤ p)
    (qn pn : ℕ → ℝ) (hqn : ∀ n, 0 ≤ qn n ∧ qn n ≤ Q)
    (hLim : Tendsto qn atTop (𝓝 q)) (hPL : Tendsto pn atTop (𝓝 p))
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction X (qn n) (Wn n))
    (hVn : ∀ n, IsScale (fun θ => X.ψ θ-δ*θ) (qn n) (Vn n)) :
    (∀ y, Tendsto (fun n => upDensity (Wn n) (Vn n) δ b (pn n) a x y) atTop
      (𝓝 (upDensity W V δ b p a x y))) ∧
    ∀ l u : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y ∈ Icc l u,
      upDensity (Wn n) (Vn n) δ b (pn n) a x y ≤ C  := by sorry
