-- Prove2me | solution 2 for Sendov.continuous_lowX_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:21:05.683946+00:00
-- url     : https://prove2.me/submissions/3e1c7ce1-dd63-4de2-8385-bba62e6fc11b

import Definitions.hex_33.hex_80.Def_Sendov_Analytic_Polar
import Definitions.hex_2a.hex_e0.Def_Sendov_Analytic_LowDegree
set_option autoImplicit false
open Sendov
theorem solution (a : ℝ) (m : ℕ) : Continuous fun t : ℝ => lowX a t ^ m := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold lowX; first | fun_prop | continuity | measurability | simp_all | aesop)
