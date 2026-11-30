-- Prove2me | solution 1 for Printed.stClique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:39:30.324709+00:00
-- url     : https://prove2.me/submissions/68311af9-e7da-41e4-90e5-3b7b30e15779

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
import Theorems.hex_5f.hex_c2.Thm_Printed_stLevelTied
import Theorems.hex_93.hex_d8.Thm_Printed_stBrute
import Theorems.hex_22.hex_23.Thm_Printed_stClique_of
import Theorems.hex_02.hex_a6.Thm_Printed_stLevelPoly


set_option autoImplicit false
section
section
open Printed
namespace Printed
theorem _root_.solution : StClique := stClique_of stBrute stLevelTied stLevelPoly
end Printed
