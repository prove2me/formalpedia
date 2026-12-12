-- Prove2me | solution 1 for MindUploadingTheory.collision_forces_target_error
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:29:18.578415+00:00
-- url     : https://prove2.me/submissions/7b6c3f60-1fb8-4b7a-8a67-c7165368c504

import Mathlib.Topology.MetricSpace.Basic

theorem solution
    {X Y Z : Type} [MetricSpace Z]
    (g : X → Y) (h : X → Z) (D : Y → Z)
    (x x' : X) (heq : g x = g x') :
    dist (h x) (h x') / 2 ≤
      max (dist (D (g x)) (h x)) (dist (D (g x')) (h x')) := by
  rw [heq, div_le_iff₀ zero_lt_two, mul_two]
  refine (dist_triangle (h x) (D (g x')) (h x')).trans ?_
  rw [dist_comm (h x) (D (g x'))]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)
