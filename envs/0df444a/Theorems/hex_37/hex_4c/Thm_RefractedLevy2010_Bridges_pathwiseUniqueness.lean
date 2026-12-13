-- Prove2me | Theorems.hex_37.hex_4c.Thm_RefractedLevy2010_Bridges_pathwiseUniqueness
-- name    : RefractedLevy2010.Bridges.pathwiseUniqueness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T09:57:51.411308+00:00
-- url     : https://prove2.me/theorems/374c313d-c8af-521f-96c9-eec88e8b8b5a
-- title:
--   Pathwise uniqueness for the exact refracted model
-- statement:
--   Two adapted regular solutions to the same refracted equation on the same driving path agree almost surely simultaneously at all times.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Theorem 1 and Lemma 12.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal

theorem RefractedLevy2010.Bridges.pathwiseUniqueness
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (δ : ℝ) (hδ : 0 ≤ δ) (b x : ℝ)
    (U V : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (hV : IsSolution X δ b x V) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = V t ω  := by sorry
