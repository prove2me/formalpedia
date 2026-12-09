-- Prove2me | Theorems.hex_27.hex_e9.Thm_Noba2021_Bridges_expectedVariationDyadic
-- name    : Noba2021.Bridges.expectedVariationDyadic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:14:43.214767+00:00
-- url     : https://prove2.me/theorems/27e915e2-594f-5143-9abe-03b5953db998
-- title:
--   Linear expected variation from clamped dyadic meshes
-- statement:
--   Measurable dyadic variations exhaust path variation with Fatou and linear increment bounds.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_55.hex_f4.Thm_Noba2021_Bridges_expectedVariationFromMeshes
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.expectedVariationDyadic {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (T : ℝ≥0) (K : ℝ≥0∞)
    (hX : ∀ᵐ ω ∂P, ∀ s, ContinuousWithinAt (fun t => X t ω) (Ici s) s)
    (hm : ∀ s, Measurable (X s))
    (hed : ∀ s t : ℝ≥0, s ≤ t →
      (∫⁻ ω, edist (X s ω) (X t ω) ∂P) ≤ (↑(t-s) : ℝ≥0∞)*K) :
    (∫⁻ ω, eVariationOn (fun s => X s ω) (Icc 0 T) ∂P) ≤ (T : ℝ≥0∞)*K := by sorry
