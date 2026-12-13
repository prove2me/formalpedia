-- Prove2me | Theorems.hex_1d.hex_da.Thm_RefractedLevy2010_Bridges_refractedScaleDiscountTerms
-- name    : RefractedLevy2010.Bridges.refractedScaleDiscountTerms
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:44:53.198818+00:00
-- url     : https://prove2.me/theorems/1dda1048-9dff-5bad-8888-6346abbcceb9
-- title:
--   Refracted scale terms converge as the discount tends to zero
-- statement:
--   Apply scale-pair convergence and absolute continuity to the derivative convolution, and dominated convergence to the compact primitive products.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem RefractedLevy2010.Bridges.refractedScaleDiscountTerms {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x Q : ℝ) (hδ : Standing X δ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hQ : 0 ≤ Q)
    (qn : ℕ → ℝ) (hqn : ∀ n, 0 ≤ qn n ∧ qn n ≤ Q) (hLim : Tendsto qn atTop (𝓝 0))
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) 0 V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction X (qn n) (Wn n))
    (hVn : ∀ n, IsScale (fun θ => X.ψ θ-δ*θ) (qn n) (Vn n)) :
    (∀ y, Tendsto (fun n => Wn n y) atTop (𝓝 (W y))) ∧
    Tendsto (fun n => w (Wn n) (Vn n) δ b x 0) atTop (𝓝 (w W V δ b x 0)) ∧
    (∀ y, Tendsto (fun n => kernel (Wn n) (Vn n) δ b x y) atTop (𝓝 (kernel W V δ b x y))) ∧
    Tendsto (fun n => z (Wn n) (Vn n) (qn n) δ b x) atTop (𝓝 1)  := by sorry
