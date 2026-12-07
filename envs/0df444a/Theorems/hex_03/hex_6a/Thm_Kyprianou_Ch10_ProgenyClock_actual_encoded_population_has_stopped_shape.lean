-- Prove2me | Theorems.hex_03.hex_6a.Thm_Kyprianou_Ch10_ProgenyClock_actual_encoded_population_has_stopped_shape
-- name    : Kyprianou.Ch10.ProgenyClock.actual_encoded_population_has_stopped_shape
-- status  : Open
-- author  : @WillR
-- created : 2026-12-07T10:55:15.735534+00:00
-- url     : https://prove2.me/theorems/036aa635-0441-5496-ac3c-78a1311ef99f
-- title:
--   The original encoded reverse population has its true live and cemetery shape
-- statement:
--   The actual finite inverse samples positive finite mass before its operational lifetime. Both terminal types give the same missing readout.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.actual_encoded_population_has_stopped_shape {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (L : Mass)
    (Z : Bool)
    (hBefore : ∀ t : Time, (t : Mass) < L →
      let θ := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
      let U := if θ = ⊤ then 0 else Y.process θ.toNNReal w
      U ≠ 0 ∧ U ≠ ⊤)
    (hAfter : ∀ t : Time, L ≤ (t : Mass) →
      let θ := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
      let U := if θ = ⊤ then 0 else Y.process θ.toNNReal w
      U = if Z then 0 else ⊤)
    (hRead : ∀ t : Time,
      let θ := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
      let U := if θ = ⊤ then 0 else Y.process θ.toNNReal w
      lampertiReverse Y w t = if U = 0 ∨ U = ⊤ then none else some U.toReal) :
    (∀ t : Time, (t : Mass) < L →
      Clock.inverse (Clock.occupation Y.process w) (t : Mass) ≠ ⊤ ∧
        Y.process (Clock.inverse (Clock.occupation Y.process w) (t : Mass)).toNNReal w ≠ ⊤) ∧
    ∀ t : Time, encodeKilled (lampertiReverse Y w t) =
      if (t : Mass) < L then
        ((Y.process (Clock.inverse (Clock.occupation Y.process w) (t : Mass)).toNNReal w).toReal,0)
      else (0,1) := by sorry
