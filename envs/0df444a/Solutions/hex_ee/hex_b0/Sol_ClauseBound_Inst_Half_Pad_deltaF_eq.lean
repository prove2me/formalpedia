-- Prove2me | solution 1 for ClauseBound.Inst.Half.Pad.deltaF_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:32:49.872896+00:00
-- url     : https://prove2.me/submissions/1653d515-5bc4-411e-9b8d-8cb34242ceba

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d3.hex_5e.Def_ClauseBound_Inst_HalfVal
import Definitions.hex_c4.hex_63.Def_ClauseBound_Inst_HalfEnc
import Definitions.hex_9d.hex_64.Def_ClauseBound_Inst_HalfTabKF
import Definitions.hex_ef.hex_6c.Def_ClauseBound_Inst_HalfTabBot
import Definitions.hex_f8.hex_8a.Def_ClauseBound_Inst_HalfPad
import Theorems.hex_b5.hex_40.Thm_ClauseBound_Inst_Half_pTab_eq
import Theorems.hex_e9.hex_2b.Thm_ClauseBound_Inst_Half_sum_map_range
import Theorems.hex_28.hex_75.Thm_Groundwork_Stepped_sum_map_range


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half
open Groundwork PaddedDescent.F ClauseBound.Part Partitions
open ClauseBound.Inst.Half.Pad
namespace ClauseBound.Inst.Half.Pad
theorem _root_.solution (h : ℕ) : deltaF h = ∑ E ∈ Finset.range (4 * h + 1), p E := by
  rw [deltaF, pTab_eq, sum_map_range]
end ClauseBound.Inst.Half.Pad
