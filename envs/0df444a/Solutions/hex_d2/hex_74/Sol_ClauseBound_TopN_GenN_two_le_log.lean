-- Prove2me | solution 1 for ClauseBound.TopN.GenN.two_le_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T00:02:08.778138+00:00
-- url     : https://prove2.me/submissions/5bc37d36-51c7-42bd-a055-ecdc3aab6e51

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_70.hex_6d.Def_ClauseBound_TopN_Defs
import Definitions.hex_7c.hex_0d.Def_ClauseBound_Gen_Defs
import Definitions.hex_e5.hex_9c.Def_ClauseBound_Gen_End
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_57.hex_06.Def_ClauseBound_TopN_Gen
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all



set_option autoImplicit false
section
open ClauseBound ClauseBound.TopN ClauseBound.TopN.GenN
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Gen ClauseBound.Gen.End Levels.Gen ClauseBound.TopN.Arith
namespace ClauseBound.TopN.GenN
theorem _root_.solution (n : ℕ) : (2 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 4) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  norm_num
end ClauseBound.TopN.GenN
