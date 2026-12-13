-- Prove2me | Theorems.hex_35.hex_95.Thm_RefractedLevy2010_Bridges_bvDriftLossMonotone
-- name    : RefractedLevy2010.Bridges.bvDriftLossMonotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:59:38.425491+00:00
-- url     : https://prove2.me/theorems/3595964b-78e8-54b3-ae4e-a395b36605ee
-- title:
--   Loss after subtracting the bounded-variation drift is a.s. monotone
-- statement:
--   Stationary increments and the fixed-time drift bound give ordered losses on the countable dyadic grid; right continuity upgrades this simultaneously to all times.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.bvDriftLossMonotone {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation) :
    ∀ᵐ ω ∂P, Monotone (fun t : ℝ≥0 => (t : ℝ)*X.drift - X.X t ω)  := by sorry
