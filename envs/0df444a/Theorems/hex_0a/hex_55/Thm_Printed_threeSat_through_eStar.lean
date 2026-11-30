-- Prove2me | Theorems.hex_0a.hex_55.Thm_Printed_threeSat_through_eStar
-- name    : Printed.threeSat_through_eStar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T11:48:25.222193+00:00
-- url     : https://prove2.me/theorems/0a552e27-bad1-44ff-b740-8524951bc0bf
-- title:
--   Printed: three Sat through e Star
-- statement:
--   **Theorem 2 in its decision form**, by the proof of Section 6: through e* = 0 for the printed
--   Definition 4.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Printed/End.lean#L109-L109
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Printed/End.lean#L109-L109

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_51.hex_75.Def_Printed_Proof
import Definitions.hex_95.hex_10.Def_Printed_LevelFrom
import Definitions.hex_37.hex_16.Def_Printed_Grouping
import Definitions.hex_2f.hex_9b.Def_Variance_Grouping
import Definitions.hex_38.hex_15.Def_Exits_End
import Definitions.hex_04.hex_fc.Def_Value_End
import Definitions.hex_75.hex_81.Def_Suffices_Main
import Definitions.hex_b7.hex_1c.Def_Enumerate_Enumeration
import Definitions.hex_bb.hex_4e.Def_Printed_End
import Theorems.hex_44.hex_23.Thm_Exits_threeSat_through_eStar

set_option autoImplicit false
section
section
open Printed

theorem Printed.threeSat_through_eStar : Sat3.ThmEveryDelta := by sorry
