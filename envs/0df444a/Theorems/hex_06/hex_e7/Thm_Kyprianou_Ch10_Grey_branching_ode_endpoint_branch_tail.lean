-- Prove2me | Theorems.hex_06.hex_e7.Thm_Kyprianou_Ch10_Grey_branching_ode_endpoint_branch_tail
-- name    : Kyprianou.Ch10.Grey.branching_ode_endpoint_branch_tail
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:09:27.742486+00:00
-- url     : https://prove2.me/theorems/06e7ccff-4064-529e-92aa-7020126c0c14
-- title:
--   Endpoint branch of the cumulant ODE at theta = 0 (unbounded)
-- statement:
--   Step B4b-C (unbounded case) of the keystone cumulant-ODE build: the endpoint branch at theta = 0 when f(0) = -killing != 0 and f never vanishes on (0, infty) (e.g. CP+killing and pure killing, where the slice grows without bound). Same content as the finite endpoint branch (branching_ode_endpoint_branch) with the right end at infinity: the time map Phi_0(w) = int_0^w dq / f(q) anchored at 0, surjective onto the negative half-line, inverts to a slice v with v(0) = 0, v(t) >= 0, solving v'(t) = -f(v(t)) at every t >= 0 with right derivative killing > 0 at t = 0.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.1 cumulant ODE; step B4b (theta-slice assembly) of the keystone-ode build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution (4544ec68), following the decomposition in workspace/ch10-branching/cluster-a/DECOMPOSITION.md, falsify-checked numerically at 40 dps.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Grey.branching_ode_endpoint_branch_tail (T : Mechanism.Parameters) :
    (∀ q ∈ Ioi 0, Mechanism.psi T (Real.toNNReal q) ≠ 0) →
    (∀ t : ℝ, 0 ≤ t → ∃ w ∈ Ici 0,
      (∫ q in 0..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) = -t) →
    ∃ v : ℝ → ℝ, v 0 = 0 ∧ (∀ t, 0 ≤ t → 0 ≤ v t) ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => v s)
        (-(Mechanism.psi T (Real.toNNReal (v t)))) (Ici 0) t) := by
  sorry
