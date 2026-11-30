-- Prove2me | Theorems.hex_16.hex_e1.Thm_P2M_Eight_ViaGrouping_corCircuits__of_02487e33d61e
-- name    : P2M_Eight_ViaGrouping_corCircuits__of_02487e33d61e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:40:39.537798+00:00
-- url     : https://prove2.me/theorems/16e1c4f3-e028-4b60-9cf5-082769c17338
-- title:
--   P2 M Eight Via Grouping cor Circuits  of 02487e33d61e: P2 M Eight Via Grouping cor Circuits  of 02487e33d61e
-- statement:
--   The circuit lower bound for E^NP with the second form of E^NP (an ordinary machine that is
--   started again after every answer).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/ViaGrouping/CorENP.lean#L62-L62
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/ViaGrouping/CorENP.lean#L62-L62

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c8.hex_1b.Def_Eight_Cor_ENP
import Definitions.hex_43.hex_8e.Def_Eight_ViaGrouping_CorDefs2
import Definitions.hex_e9.hex_11.Def_Eight_ViaGrouping_CorGraph
import Mathlib.Tactic
import Definitions.hex_93.hex_7c.Def_Eight_ViaGrouping_CorENP
import Theorems.hex_8b.hex_66.Thm_P2M_CircuitLowerBound_corCircuits__of_9b88f614dd99

set_option autoImplicit false
section
section
open Eight Eight.ViaGrouping
open ENP Groundwork Turing CircuitLowerBound

theorem P2M_Eight_ViaGrouping_corCircuits__of_02487e33d61e (hEng : StEngine) : ENP.CorCircuits' := by sorry

alias «Eight».«ViaGrouping».«corCircuits'_of» := P2M_Eight_ViaGrouping_corCircuits__of_02487e33d61e
