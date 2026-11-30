-- Prove2me | solution 1 for FromPrinted.SplitSat.eth_and_seth_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:33:17.595823+00:00
-- url     : https://prove2.me/submissions/ec16a67e-aa19-45e4-ab5c-6123eafa44b0

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2c.hex_67.Def_FromPrinted_SatDefs
import Definitions.hex_8e.hex_7e.Def_FromPrinted_Core
import Definitions.hex_bb.hex_4e.Def_Printed_End
import Definitions.hex_6a.hex_36.Def_SplitSat_Simulate
import Definitions.hex_ab.hex_97.Def_SplitSat_Main
import Definitions.hex_df.hex_93.Def_WidthK_Top_EndLemmas
import Mathlib.Tactic
import Definitions.hex_57.hex_8e.Def_FromPrinted_SplitSat
import Theorems.hex_27.hex_a0.Thm_FromPrinted_SplitSat_stTiedTM
import Theorems.hex_7d.hex_5a.Thm_FromPrinted_SplitSat_stTiedThreeTM
import Theorems.hex_ef.hex_c7.Thm_FromPrinted_SplitSat_endFrom
import Theorems.hex_cb.hex_04.Thm_SplitSat_endFrom
import Theorems.hex_b3.hex_8a.Thm_SplitSat_stTiedTM
import Theorems.hex_10.hex_ef.Thm_SplitSat_stTiedThreeTM


set_option autoImplicit false
section
section
open Groundwork Groundwork.Prog Groundwork.Prog.SatTopK WidthK.Prog UniformInK Paper Eight.ViaGrouping SplitSat
open scoped NNReal ENNReal
open FromPrinted FromPrinted.SplitSat
namespace FromPrinted.SplitSat
theorem _root_.solution : ThreeSatStatement := endFrom stTiedTM stTiedThreeTM
end FromPrinted.SplitSat
