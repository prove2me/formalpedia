-- Prove2me | Theorems.hex_22.hex_27.Thm_Kyprianou_Ch06_WorkerC_rightEnvelopeCadlag
-- name    : Kyprianou.Ch06.WorkerC.rightEnvelopeCadlag
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:52:09.599345+00:00
-- url     : https://prove2.me/theorems/2227b552-fba0-5eaa-87ee-5fd3be2b4f4f
-- title:
--   Measurable monotone cadlag right envelope of countable coordinate observations
-- statement:
--   For a cofinal sequence of nonnegative observation times and measurable nonnegative observations, the infimum of all strictly later observations defines measurable marginals and nondecreasing right-continuous paths with finite left limits, for every sample point. No simultaneous regularity of the original coordinate product is assumed.
-- source:
--   Genuine path-space construction for the killed bivariate ladder process in Kyprianou (2006), Theorem 6.10.

import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRight
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.rightEnvelopeCadlag {Omega : Type} [MeasurableSpace Omega]
    (d : Nat → NNReal) (hcofinal : ∀ t : NNReal, ∃ i, t < d i)
    (Y : Nat → Omega → NNReal) (hY : ∀ i, Measurable (Y i)) :
    let R : NNReal → Omega → NNReal :=
      fun t w => sInf ((fun i => Y i w) '' {i | t < d i})
    (∀ t, Measurable (R t)) ∧
    (∀ w, Monotone (fun t => R t w)) ∧
    (∀ w t, ContinuousWithinAt (fun u => R u w) (Ici t) t ∧
      (t = 0 ∨ ∃ a : NNReal, Tendsto (fun u => R u w) (nhdsWithin t (Iio t)) (nhds a))) := by
  sorry
