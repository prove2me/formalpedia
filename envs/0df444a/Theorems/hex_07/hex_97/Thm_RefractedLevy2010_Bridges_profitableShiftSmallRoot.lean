-- Prove2me | Theorems.hex_07.hex_97.Thm_RefractedLevy2010_Bridges_profitableShiftSmallRoot
-- name    : RefractedLevy2010.Bridges.profitableShiftSmallRoot
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:44:53.026838+00:00
-- url     : https://prove2.me/theorems/0797cc5d-2262-58f2-ac3e-8e8e71b0d0df
-- title:
--   The shifted inverse root tends to zero in the profitable case
-- statement:
--   Identify the exponent derivative at zero with the actual driver mean. The positive drift margin gives the root bound and the ratio limit.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.profitableShiftSmallRoot {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : 0 < δ) (hm : Integrable (X.X 1) P)
    (hprofit : δ < ∫ ω,X.X 1 ω ∂P)
    (qn rn : ℕ → ℝ) (hqn : ∀ n, 0 < qn n) (hZero : Tendsto qn atTop (𝓝 0))
    (hrn : ∀ n, IsRoot (fun θ => X.ψ θ-δ*θ) (qn n) (rn n)) :
    let m := ∫ ω,X.X 1 ω ∂P
    (∀ n, 0 < rn n) ∧ Tendsto rn atTop (𝓝 0) ∧
    Tendsto (fun n => qn n/rn n) atTop (𝓝 (m-δ)) ∧
    Tendsto (fun θ : ℝ => X.ψ θ/θ) (𝓝[>] 0) (𝓝 m) ∧
    ∀ θ > 0, 0 < X.ψ θ  := by sorry
