-- Prove2me | solution 3 for FriedCrossing.ClusterMatrix.det_smul_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:50.979486+00:00
-- url     : https://prove2.me/submissions/52437e4c-2908-4a18-b436-a004706051da

import Definitions.hex_d0.hex_fb.Def_B1s_fried_crossing_purezeros_9_08
import Definitions.hex_ab.hex_37.Def_B1s_fried_cluster_matrices_9_10
set_option autoImplicit true
set_option linter.style.header false
open FriedCrossing
open Filter Topology Matrix Polynomial
open FriedCrossing.ClusterMatrix
theorem solution (s : ℝ) : (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = s ^ 2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold det; first | rfl | simp_all | ring | omega | grind | aesop)
