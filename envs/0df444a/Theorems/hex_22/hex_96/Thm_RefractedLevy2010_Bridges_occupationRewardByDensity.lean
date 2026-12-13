-- Prove2me | Theorems.hex_22.hex_96.Thm_RefractedLevy2010_Bridges_occupationRewardByDensity
-- name    : RefractedLevy2010.Bridges.occupationRewardByDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:39:00.359278+00:00
-- url     : https://prove2.me/theorems/22964b48-275e-57ef-afdf-7a36c3aba67f
-- title:
--   Integrate arbitrary nonnegative rewards against a killed occupation density
-- statement:
--   Tonelli identifies the weighted path-and-clock pushforward with the density measure on all Borel sets. Integrate the reward by measure transport.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory Set Filter RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.occupationRewardByDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Measurable (Function.uncurry U))
    (q : ℝ) (T : Ω → ℝ≥0∞) (hT : Measurable T)
    (f : ℝ → ℝ) (hf : HasDensity P U q T f)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ t : ℝ≥0, ∫⁻ ω, if (t : ℝ≥0∞) < T ω then
      ENNReal.ofReal (Real.exp (-q*(t : ℝ))) * g (U t ω) else 0 ∂P ∂positiveTimeLebesgue) =
      ∫⁻ y, ENNReal.ofReal (f y) * g y  := by sorry
