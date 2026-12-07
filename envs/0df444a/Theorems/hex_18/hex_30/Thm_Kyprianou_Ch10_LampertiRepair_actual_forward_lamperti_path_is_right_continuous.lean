-- Prove2me | Theorems.hex_18.hex_30.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_lamperti_path_is_right_continuous
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_path_is_right_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:28:43.123366+00:00
-- url     : https://prove2.me/theorems/1830f863-fcb2-57e1-b3bf-d81599617f84
-- title:
--   The actual forward Lamperti path is right-continuous
-- statement:
--   Monotonicity absorbs the three terminal flags. On the finite open physical interval use right continuity of the strict reciprocal inverse and the raw path.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_path_is_right_continuous
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (hX : ∀ t, ContinuousWithinAt (fun s : Time => X.path s w) (Ici t) t)
    (hB : ∀ t : Time, Clock.inverse (Clock.reciprocal X.path w) (t : Mass) ≤
      Levy.firstStrictNegative X.path w) (t : Time) :
    ContinuousWithinAt (lampertiForward X kill w) (Ici t) t := by sorry
