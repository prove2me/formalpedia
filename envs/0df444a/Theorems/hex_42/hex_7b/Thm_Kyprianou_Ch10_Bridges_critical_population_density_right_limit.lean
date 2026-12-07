-- Prove2me | Theorems.hex_42.hex_7b.Thm_Kyprianou_Ch10_Bridges_critical_population_density_right_limit
-- name    : Kyprianou.Ch10.Bridges.critical_population_density_right_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:44:13.471331+00:00
-- url     : https://prove2.me/theorems/427bee79-02b2-5bd1-b891-6689bb345540
-- title:
--   Critical population density is right continuous at a finite population
-- statement:
--   Take the right limit in the state and then apply the continuous finite-state mass-to-density conversion.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.critical_population_density_right_limit
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x t : Time) (w : Ω)
    (hRc : Tendsto (fun s : Time => Y.process s w)
      (nhdsWithin t (Ici t)) (nhds (Y.process t w)))
    (hFin : Y.process t w ≠ ⊤)
    (a : ℕ → Time) (ha : Tendsto a atTop (nhds t)) (hge : ∀ n, t ≤ a n) :
    Tendsto (fun n => populationDensity Y 0 x (a n) w) atTop (nhds (populationDensity Y 0 x t w)) := by sorry
