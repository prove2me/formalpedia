-- Prove2me | solution 1 for Coding.stOccNetCounts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:32:22.479197+00:00
-- url     : https://prove2.me/submissions/a5ba5496-f558-43e0-85cd-0840d7976bbe

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_67.hex_a8.Def_Coding_Occ
import Definitions.hex_e4.hex_f3.Def_Coding_Padding
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_55.hex_4f.Def_Eight_ViaGrouping_SatPsi
import Definitions.hex_e3.hex_df.Def_Eight_SecProof_Network
import Definitions.hex_63.hex_60.Def_Coding_OccMore
import Theorems.hex_3d.hex_e2.Thm_Coding_stOccNetCountsOf
import Theorems.hex_23.hex_c9.Thm_Coding_stOccNet
import Theorems.hex_fe.hex_fd.Thm_Coding_stPaddingValue
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all



set_option autoImplicit false
section
section
open Coding
open Finset Groundwork Groundwork.Prog Groundwork.Prog.Count Eight.SecNetworks Eight.ViaGrouping
variable {g : ℕ} {Φ : Fml}
namespace Coding
theorem _root_.solution : StOccNetCounts := stOccNetCountsOf stOccNet stPaddingValue
end Coding
