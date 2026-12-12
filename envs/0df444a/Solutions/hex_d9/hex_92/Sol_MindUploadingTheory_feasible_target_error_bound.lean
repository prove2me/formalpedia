-- Prove2me | solution 1 for MindUploadingTheory.feasible_target_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:27:54.811624+00:00
-- url     : https://prove2.me/submissions/fae357d9-12a3-427b-bd4d-b920e150bb20

import Mathlib.Topology.MetricSpace.Basic

theorem solution
    {X Y Z : Type} [MetricSpace Y] [MetricSpace Z]
    (g : X → Y) (h : X → Z) (c ε η : ℝ)
    (hc : 0 < c) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hsep : ∀ x x' : X, c * dist (h x) (h x') ≤ dist (g x) (g x'))
    (x xhat : X) (y : Y)
    (hnoise : dist (g x) y ≤ ε)
    (hresidual : dist (g xhat) y ≤ η) :
    dist (h xhat) (h x) ≤ (ε + η) / c := by
  apply (le_div_iff₀ hc).2
  rw [mul_comm]
  calc
    _ ≤ dist (g xhat) (g x) := hsep xhat x
    _ ≤ dist (g xhat) y + dist y (g x) := dist_triangle _ _ _
    _ ≤ η + ε := add_le_add hresidual (by rwa [dist_comm])
    _ = ε + η := add_comm _ _
