-- Prove2me | solution 2 for WilliamsonShmoys.connected_component_partition_class_self__p2m_aaa6544b_d68f_4c85_b504_f8764908a143_a3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:52.569418+00:00
-- url     : https://prove2.me/submissions/d53bb8a1-b174-492a-bbfe-98e7e4d84d9a

import Mathlib
open Classical
open SimpleGraph
theorem solution {V : Type} [Fintype V] [LinearOrder V] (M : SimpleGraph V) (v : V) : v ∈ Finset.univ.filter (fun w => M.Reachable v w) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
