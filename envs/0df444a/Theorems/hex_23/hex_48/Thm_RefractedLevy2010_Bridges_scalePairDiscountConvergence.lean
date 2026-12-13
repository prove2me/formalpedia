-- Prove2me | Theorems.hex_23.hex_48.Thm_RefractedLevy2010_Bridges_scalePairDiscountConvergence
-- name    : RefractedLevy2010.Bridges.scalePairDiscountConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:26:22.833812+00:00
-- url     : https://prove2.me/theorems/2348bcd9-1e72-538a-8107-ba6674fbd1b2
-- title:
--   Both scale functions converge as the discount changes in either variation regime
-- statement:
--   The exact origin values are stable, and the positive-level transform convergence gives local uniform scale convergence.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 650000

theorem RefractedLevy2010.Bridges.scalePairDiscountConvergence {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q Q : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q) (hQ : q ≤ Q)
    (qn : ℕ → ℝ) (hqn : ∀ n, 0 ≤ qn n ∧ qn n ≤ Q) (hLim : Tendsto qn atTop (𝓝 q))
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction X (qn n) (Wn n))
    (hVn : ∀ n, IsScale (fun θ => X.ψ θ-δ*θ) (qn n) (Vn n)) :
    (∀ x, Tendsto (fun n => Wn n x) atTop (𝓝 (W x))) ∧
    (∀ x, Tendsto (fun n => Vn n x) atTop (𝓝 (V x))) ∧
    ∀ K : Set ℝ, K ⊆ Ici 0 → IsCompact K →
      TendstoUniformlyOn Wn W atTop K ∧ TendstoUniformlyOn Vn V atTop K  := by sorry
