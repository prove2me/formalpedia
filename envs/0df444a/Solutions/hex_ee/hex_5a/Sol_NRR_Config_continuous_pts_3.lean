-- Prove2me | solution 3 for NRR.Config.continuous_pts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:14.878113+00:00
-- url     : https://prove2.me/submissions/860b6ba4-5d81-4ada-af71-830b210f991e

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
set_option autoImplicit true
open NRR
open NRR
open NRR.Config
theorem solution {n : ℕ} : Continuous fun s : Config n => s.pts := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Config; try unfold s.pts; first | fun_prop | continuity | measurability | simp_all | aesop)
