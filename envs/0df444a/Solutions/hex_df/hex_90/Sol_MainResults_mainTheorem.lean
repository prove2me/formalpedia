-- Prove2me | solution 1 for MainResults.mainTheorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T16:03:41.464453+00:00
-- url     : https://prove2.me/submissions/545a887a-bf45-450e-9177-856e13848099

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_34.hex_4a.Def_MainResults
import Definitions.hex_06.hex_d4.Def_CountedRoute_Main
import Definitions.hex_b7.hex_a4.Def_NamesInOrder_Main
import Definitions.hex_a5.hex_c3.Def_Wrap_Main
import Definitions.hex_a0.hex_da.Def_Eth_16a5ce4_Solution_Definitions
import Theorems.hex_77.hex_c1.Thm_CountedRoute_mainTheoremHolds
import Theorems.hex_47.hex_e6.Thm_NamesInOrder_mainTheoremHolds


set_option autoImplicit false

namespace MainResults
theorem _root_.solution : MainResults.MainTheorem := CountedRoute.mainTheoremHolds
end MainResults
