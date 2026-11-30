-- Prove2me | Theorems.hex_47.hex_e6.Thm_NamesInOrder_mainTheoremHolds
-- name    : NamesInOrder.mainTheoremHolds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:44:29.056198+00:00
-- url     : https://prove2.me/theorems/47e625fd-4bd6-4d1f-87b1-ff879d85335f
-- title:
--   Names In Order: main Theorem Holds
-- statement:
--   **The Main Theorem**.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/maintheorem/NamesInOrder/Main.lean#L40-L40
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/maintheorem/NamesInOrder/Main.lean#L40-L40

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_90.hex_cb.Def_NamesInOrder_Defs
import Definitions.hex_bc.hex_88.Def_NamesInOrder_Arith
import Definitions.hex_06.hex_cb.Def_NamesInOrder_Chain
import Definitions.hex_4e.hex_c7.Def_NamesInOrder_General
import Definitions.hex_88.hex_9c.Def_MainRoute_GeneralMain
import Definitions.hex_5c.hex_a4.Def_PairsToBound_Main
import Definitions.hex_b7.hex_a4.Def_NamesInOrder_Main
set_option autoImplicit false
section
section
open NamesInOrder
open MainRoute PairsToBound

theorem NamesInOrder.mainTheoremHolds : MainTheoremHolds := by sorry
