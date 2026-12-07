-- Prove2me | Theorems.hex_31.hex_64.Thm_Kyprianou_Ch10_LampertiRepair_positive_autonomous_ode_on_finite_horizon
-- name    : Kyprianou.Ch10.LampertiRepair.positive_autonomous_ode_on_finite_horizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:49:39.94448+00:00
-- url     : https://prove2.me/theorems/3164be90-172a-5b8c-981b-7361023cd72e
-- title:
--   A positive scalar autonomous flow exists on the finite horizon
-- statement:
--   Apply the finite interval autonomous construction, using the lower and upper barriers to stay in the positive domain.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Metric
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.positive_autonomous_ode_on_finite_horizon (f : ℝ → ℝ) (x T B : ℝ) (hx : 0 < x) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hUpper : ∀ z ≥ 0, f z ≤ B*(1+z))
    (hLower : ∀ R > 0, ∃ A ≥ 0, ∀ z ∈ Icc 0 R, -A*z ≤ f z)
    (hLip : ∀ l R : ℝ, 0 < l → l ≤ R → ∃ K : ℝ≥0, LipschitzOnWith K f (Icc l R)) :
    ∃ y : ℝ → ℝ, y 0 = x ∧ ∀ t ∈ Icc 0 T,
      0 < y t ∧ HasDerivWithinAt y (f (y t)) (Icc 0 T) t := by
  sorry
