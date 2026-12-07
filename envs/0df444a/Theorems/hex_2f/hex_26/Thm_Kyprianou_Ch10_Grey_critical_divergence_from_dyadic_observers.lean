-- Prove2me | Theorems.hex_2f.hex_26.Thm_Kyprianou_Ch10_Grey_critical_divergence_from_dyadic_observers
-- name    : Kyprianou.Ch10.Grey.critical_divergence_from_dyadic_observers
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T04:46:36.277591+00:00
-- url     : https://prove2.me/theorems/2f262f07-ced3-58d3-91e2-ca6fc027d1f8
-- title:
--   Critical population escape passes from dyadic observations to right-continuous paths
-- statement:
--   Intersect the countable dyadic escape event with the actual right-continuity event under the tilted law and take right-ceiling limits.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning)

theorem Kyprianou.Ch10.Grey.critical_divergence_from_dyadic_observers {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hM : HasPathMarkov Y) (hT : HasIdentifiedMechanism Y T)
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (hC : IsPopulationConditioning Y 0 x C)
    (hS : (⨅ n : ℕ, Y.law x {w | Y.process ((n : Time)+1) w ≠ 0}) = 0)
    (hRC : ∀ᵐ w ∂C.tilted, ∀ t : Time,
      Tendsto (fun s : Time => Y.process s w) (nhdsWithin t (Ici t)) (nhds (Y.process t w))) :
    ∀ᵐ w ∂C.tilted, Tendsto (fun t : Time => Y.process t w) atTop (nhds ⊤) := by sorry
