-- Prove2me | solution 1 for ZeroFreeRRG.Hardcore.coloring_bethe_degree_convexity
-- status  : ACCEPTED   (prove)
-- author  : @wcysai
-- created : 2026-11-13T06:35:16.832047+00:00
-- url     : https://prove2.me/submissions/b36515d1-e400-4163-b66e-1362d43843b6

import Theorems.hex_f7.hex_d3.Thm_ZeroFreeRRG_Hardcore_convex_interpolation_of_monotone_increments
import Theorems.hex_b4.hex_6c.Thm_ZeroFreeRRG_Hardcore_coloring_vertex_entropy_increment
import Mathlib
set_option autoImplicit false
open MeasureTheory Set ZeroFreeRRG.Hardcore

theorem solution (q : ℕ) (hq : 3 ≤ q)
    (ν : ProbabilityMeasure ((.potts q : Model).Spin → ℝ)) (hν : ν ∈ cavityLaws (.potts q) 0) :
    ConvexOn ℝ (Set.Ici 0) (fun s => betheR (.potts q) 0 s ν) := by
  let v : ℕ → ℝ := fun k => betheK (.potts q) 0 k ν
  have hv : ∀ n, v (n+1)-v n ≤ v (n+2)-v (n+1) := by
    intro n
    have h := coloring_vertex_entropy_increment q hq ν hν n
    dsimp [v,betheK] at *
    push_cast at *
    linarith
  have hh := convex_interpolation_of_monotone_increments v hv
  convert hh using 1
  funext s
  dsimp [betheR,v]
