-- Prove2me | solution 2 for NRR.Config.continuous_pts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:39:59.694286+00:00
-- url     : https://prove2.me/submissions/c9ab9ed8-d4df-4a14-83c0-66dbae53af6c

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
set_option autoImplicit true
open NRR
open NRR
open NRR.Config
theorem solution {n : ℕ} : Continuous fun s : Config n => s.pts := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
