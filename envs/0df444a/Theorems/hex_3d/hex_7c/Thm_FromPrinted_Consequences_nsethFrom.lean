-- Prove2me | Theorems.hex_3d.hex_7c.Thm_FromPrinted_Consequences_nsethFrom
-- name    : FromPrinted.Consequences.nsethFrom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:26:09.836829+00:00
-- url     : https://prove2.me/theorems/3d7c8989-97f8-43cc-9f1c-a5f5aff24194
-- title:
--   Consequences: nseth From
-- statement:
--   **«NSETH … is false as well»** (the sentence after Corollary 5), for Turing machines and
--   nondeterministic time in verifier form (`Eight.NSETH_TM`), from the two statements that name the
--   machines, as hypotheses: the machine for k-SAT is that of `StSmallWidths` for k ≤ 3 and that of
--   `StVerifier` for k > 3.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FromPrinted/Verifier.lean#L72-L78
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FromPrinted/Verifier.lean#L72-L78

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2c.hex_67.Def_FromPrinted_SatDefs
import Definitions.hex_8e.hex_7e.Def_FromPrinted_Core
import Definitions.hex_57.hex_8e.Def_FromPrinted_SplitSat
import Definitions.hex_d4.hex_24.Def_Eight_ViaGrouping_CorNSETH
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Definitions.hex_b6.hex_a2.Def_FromPrinted_Verifier
set_option autoImplicit false
section
section
open Groundwork Groundwork.Prog CountKSat Paper Eight Eight.ViaGrouping
open SplitSat hiding core3 StCore3Eq StCore3 SATsplit StSATsplit StTiedTM StTiedThreeTM ThreeSatStatement
open FromPrinted.SplitSat
open FromPrinted FromPrinted.Consequences

theorem FromPrinted.Consequences.nsethFrom (hV : StVerifier) (hS : StSmallWidths) : NsethFalse := by sorry
