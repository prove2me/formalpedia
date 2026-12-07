-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.stopped_population_density_as_reverse_height
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:48:50.871325+00:00
-- url     : https://prove2.me/submissions/62e76aa2-1b7d-40b3-8ef9-75c282108b9d

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x t : Time) (w : Ω) :
    let φ := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
    (if φ = ⊤ then 0 else populationDensity Y 0 x φ.toNNReal w) =
      (match lampertiReverse Y w t with
       | none => 0
       | some z => ENNReal.ofReal (z / (x : ℝ))) := by
  intro φ
  let y := Y.process φ.toNNReal w
  change (if φ = ⊤ then 0 else populationDensity Y 0 x φ.toNNReal w) =
    (match (if φ = ⊤ then none else if y = ⊤ then none else some y.toReal) with
     | none => 0
     | some z => ENNReal.ofReal (z / (x : ℝ)))
  by_cases hφ : φ = ⊤
  · simp [hφ]
  · rw [if_neg hφ, if_neg hφ]
    by_cases hy : y = ⊤
    · rw [if_pos hy]
      simp [populationDensity, show Y.process φ.toNNReal w = ⊤ from hy]
    · rw [if_neg hy]
      simp [populationDensity, y]
