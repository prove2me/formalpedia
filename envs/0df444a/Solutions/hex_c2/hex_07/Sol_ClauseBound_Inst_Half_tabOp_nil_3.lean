-- Prove2me | solution 3 for ClauseBound.Inst.Half.tabOp_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:15.826068+00:00
-- url     : https://prove2.me/submissions/c9c07438-5cb9-4949-8f8b-9de98a26780e

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_99.hex_6f.Def_ClauseBound_Inst_HalfTab
import Definitions.hex_fa.hex_d5.Def_ClauseBound_Boson_Size
import Definitions.hex_42.hex_96.Def_PaddedDescent_F_LenList
import Definitions.hex_67.hex_33.Def_ClauseBound_Inst_HalfTabSpec
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half
open Finset Groundwork PaddedDescent.F ClauseBound.Inst.Rec ClauseBound.Boson
theorem solution (pad : U) (W : ℕ) (flat : List (List ℕ)) : tabOp pad W flat [] = cap pad [] (oneT flat) := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
