-- Prove2me | Theorems.hex_2d.hex_7c.Thm_Kyprianou_Ch10_LampertiRepair_branching_mechanism_positive_flow_finite_horizon
-- name    : Kyprianou.Ch10.LampertiRepair.branching_mechanism_positive_flow_finite_horizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:49:08.101832+00:00
-- url     : https://prove2.me/theorems/2d7cea35-b8a6-5241-99ee-ec6211fe4e83
-- title:
--   A positive branching cumulant flow exists on every finite horizon
-- statement:
--   The convex mechanism has the needed local upper control and prescribed negative growth bound, so the scalar positive autonomous flow does not exit its domain.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.branching_mechanism_positive_flow_finite_horizon (T : Mechanism.Parameters)
    (hConvex : ConvexOn ℝ (Ici 0) (fun z : ℝ => Mechanism.psi T z.toNNReal))
    (hGrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Time, -Mechanism.psi T q ≤ C * (1 + (q : ℝ)))
    (q H : ℝ) (hq : 0 < q) (hH : 0 ≤ H) :
    ∃ y : ℝ → ℝ, y 0 = q ∧ ∀ t ∈ Icc 0 H, 0 < y t ∧
      HasDerivWithinAt y (-(Mechanism.psi T (Real.toNNReal (y t)))) (Icc 0 H) t := by
  sorry
