-- Prove2me | solution 1 for Eight.stFact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:43:33.883206+00:00
-- url     : https://prove2.me/submissions/e55ea025-160a-4749-a10e-a7f0acac534f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7c.hex_66.Def_Eight_SecCrossing_Identity
import Definitions.hex_62.hex_e1.Def_Eight_SecCrossing_Blocks
import Definitions.hex_6b.hex_50.Def_Eight_SecCrossing_PiecesAC
import Definitions.hex_07.hex_d6.Def_Eight_SecCrossing_MulOut
import Definitions.hex_a7.hex_33.Def_Eight_SecCrossing_Chunk
import Definitions.hex_7b.hex_a8.Def_Eight_SecCrossing_Fact
import Definitions.hex_77.hex_ba.Def_Eight_SecCrossing_Cert
import Definitions.hex_d0.hex_38.Def_Eight_SecCrossing_LemPieces
import Theorems.hex_dc.hex_8e.Thm_Eight_A_eq_sum_subsets
import Theorems.hex_fb.hex_54.Thm_Eight_stAMul
import Theorems.hex_46.hex_b7.Thm_Eight_stChunk
import Theorems.hex_e5.hex_d0.Thm_Eight_stFact_of


set_option autoImplicit false
section
section
open Eight
open Groundwork
namespace Eight
theorem _root_.solution : StFact := stFact_of stChunk stAMul A_eq_sum_subsets
end Eight
