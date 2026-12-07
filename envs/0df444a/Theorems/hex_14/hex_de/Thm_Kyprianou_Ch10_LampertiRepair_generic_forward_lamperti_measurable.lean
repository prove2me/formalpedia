-- Prove2me | Theorems.hex_14.hex_de.Thm_Kyprianou_Ch10_LampertiRepair_generic_forward_lamperti_measurable
-- name    : Kyprianou.Ch10.LampertiRepair.generic_forward_lamperti_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:58:00.199641+00:00
-- url     : https://prove2.me/theorems/14de7967-fa0f-50a1-ac4c-0759e4160d04
-- title:
--   A right-continuous measurable driver has a measurable forward Lamperti observation
-- statement:
--   The reciprocal occupation, strict downcrossing and evaluation at the inverse are all measurable on the same path space.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.generic_forward_lamperti_measurable {Ω : Type} [m : MeasurableSpace Ω] (X : Time → Ω → ℝ)
    (hX : ∀ t, Measurable (X t))
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (kill : Ω → Mass) (hk : Measurable kill) (t : Time) :
    Measurable (fun w =>
      let θ := Clock.inverse (Clock.reciprocal X w) (t : Mass)
      let τ := Levy.firstStrictNegative X w
      if kill w ≠ ⊤ ∧ kill w ≤ θ then (⊤ : Mass)
      else if τ ≠ ⊤ ∧ τ ≤ θ then 0
      else if θ = ⊤ then ⊤
      else ENNReal.ofReal (X θ.toNNReal w)) := by
  sorry
