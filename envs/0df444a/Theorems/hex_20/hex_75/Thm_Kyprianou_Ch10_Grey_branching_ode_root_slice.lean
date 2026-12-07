-- Prove2me | Theorems.hex_20.hex_75.Thm_Kyprianou_Ch10_Grey_branching_ode_root_slice
-- name    : Kyprianou.Ch10.Grey.branching_ode_root_slice
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:07:57.612355+00:00
-- url     : https://prove2.me/theorems/20755ef7-0339-589b-9c52-c1933620586b
-- title:
--   Constant cumulant-ODE slice at a root of the branching mechanism
-- statement:
--   Step B4b-A of the keystone cumulant-ODE build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution: the constant theta-slice at a root of the branching mechanism. If f(theta) = psi_T(theta) = 0 then the constant slice v = theta satisfies the cumulant ODE: its derivative is 0 = -f(theta), it stays nonnegative, and v(0) = theta. This covers every root case of the assembly -- the Feller root theta = 14/9, the root theta = 0 when killing = 0 (since psi_T(0) = -killing), and every interior root of a general mechanism. The non-root cases (f(theta) != 0 with theta > 0, the interior branch; theta = 0 with killing > 0, departure from 0) are separate nodes in the same step.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.1 cumulant ODE; step B4b-A (constant root slice) of the keystone-ode build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution (4544ec68), following the decomposition in workspace/ch10-branching/cluster-a/DECOMPOSITION.md, falsify-checked numerically at 40 dps.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Grey.branching_ode_root_slice (T : Mechanism.Parameters) :
    ∀ (θ : ℝ≥0), Mechanism.psi T θ = 0 →
      ∃ v : ℝ → ℝ, v 0 = θ ∧ (∀ t, 0 ≤ t → 0 ≤ v t) ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => v s)
          (-(Mechanism.psi T (Real.toNNReal (v t)))) (Ici 0) t) := by
  sorry
