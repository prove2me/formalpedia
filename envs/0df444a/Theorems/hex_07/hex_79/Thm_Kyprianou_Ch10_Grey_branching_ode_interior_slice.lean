-- Prove2me | Theorems.hex_07.hex_79.Thm_Kyprianou_Ch10_Grey_branching_ode_interior_slice
-- name    : Kyprianou.Ch10.Grey.branching_ode_interior_slice
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:10:16.232489+00:00
-- url     : https://prove2.me/theorems/07796655-2a23-5154-ac6a-4b5b116ab77b
-- title:
--   Interior theta-slice of the cumulant ODE at a non-root
-- statement:
--   Step B4b-B of the keystone cumulant-ODE build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution: the interior theta-slice. For theta > 0 with f(theta) = psi_T(theta) != 0, the slice v(., theta) is the inverse time-map branch on the maximal nonvanishing interval around theta (B4a, or its right-unbounded tail variant when f < 0 and no root lies above theta), with surjectivity discharged from B3's endpoint divergences: at a root endpoint, at 0 under the convexity linear bound, and on the tail by B2's linear lower bound. The root case f(theta) = 0 is the constant slice (node branching_ode_root_slice) and the theta = 0 corner is the endpoint branch.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.1 cumulant ODE; step B4b (theta-slice assembly) of the keystone-ode build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution (4544ec68), following the decomposition in workspace/ch10-branching/cluster-a/DECOMPOSITION.md, falsify-checked numerically at 40 dps.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Grey.branching_ode_interior_slice (T : Mechanism.Parameters) :
    ∀ (θ : ℝ≥0), 0 < (θ : ℝ) → Mechanism.psi T θ ≠ 0 →
      ∃ v : ℝ → ℝ, v 0 = θ ∧ (∀ t, 0 ≤ t → 0 ≤ v t) ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => v s)
          (-(Mechanism.psi T (Real.toNNReal (v t)))) (Ici 0) t) := by
  sorry
