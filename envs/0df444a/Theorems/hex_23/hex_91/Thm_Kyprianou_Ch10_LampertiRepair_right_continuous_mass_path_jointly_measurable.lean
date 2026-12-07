-- Prove2me | Theorems.hex_23.hex_91.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_mass_path_jointly_measurable
-- name    : Kyprianou.Ch10.LampertiRepair.right_continuous_mass_path_jointly_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:38:00.114846+00:00
-- url     : https://prove2.me/theorems/23910fab-d636-5628-b47d-fee0ad76417e
-- title:
--   Right-continuous population paths have jointly measurable evaluations
-- statement:
--   Map the extended nonnegative mass homeomorphically to the unit interval; measurable real sections and right continuity give the joint result.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Metrizable.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.right_continuous_mass_path_jointly_measurable
    {Ω : Type} [MeasurableSpace Ω] (F : Time → Ω → Mass)
    (hF : ∀ t, Measurable (F t))
    (hR : ∀ w t, ContinuousWithinAt (fun s => F s w) (Ici t) t) :
    Measurable (fun z : Time × Ω => F z.1 z.2) := by sorry
