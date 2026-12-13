-- Prove2me | Theorems.hex_22.hex_63.Thm_RefractedLevy2010_Bridges_classicalBVNoCreep
-- name    : RefractedLevy2010.Bridges.classicalBVNoCreep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:52:53.065608+00:00
-- url     : https://prove2.me/theorems/22631ea5-2031-5e76-9709-6b0988220278
-- title:
--   No downward creeping in the classical bounded-variation band
-- statement:
--   Use an auxiliary positive discount and exact positive root. The known bounded-variation no-creeping theorem applies without integrable mean or an extra standing condition.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.classicalBVNoCreep {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0)) (hBV : X.BoundedVariation)
    (a x : ℝ) (ha : 0 < a) (hx : x ∈ Icc 0 a) :
    let U := baseProcess X x
    ∀ᵐ ω ∂P, lower U 0 ω < upper U a ω →
      U (lower U 0 ω).toNNReal ω ≠ 0  := by sorry
