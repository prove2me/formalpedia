-- Prove2me | solution 2 for EnvyFreeCakeCore.lipschitz_grid_snap_eps_ef
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:38.120331+00:00
-- url     : https://prove2.me/submissions/98a01658-3eae-46a0-b3dc-96220cf1e3e6

import Mathlib
import Definitions.hex_22.hex_87.Def_EnvyFreeCakeCore_86AS8D

open EnvyFreeCakeCore
theorem solution
    (u_own u_other g_own g_other delta E1 E2 eps : Int)
    (hef : u_other - u_own ≤ delta)
    (h1 : u_own - E1 ≤ g_own)
    (h2 : g_other ≤ u_other + E2)
    (hbud : delta + E1 + E2 ≤ eps) :
    g_other - g_own ≤ eps := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
