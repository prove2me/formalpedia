-- Prove2me | Theorems.hex_35.hex_b5.Thm_CountKSatRate_Pad_pad_append
-- name    : CountKSatRate.Pad.pad_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:27:12.530476+00:00
-- url     : https://prove2.me/theorems/35b5c4a8-afe6-4756-a4ba-267c012bf99b
-- title:
--   Pad: pad append
-- statement:
--   Doubling the pad.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSatRate/Pad.lean#L53-L54
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSatRate/Pad.lean#L53-L54

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9b.hex_3b.Def_CountKSatRate_Interfaces
import Definitions.hex_a9.hex_69.Def_CountKSat_Host
import Definitions.hex_5c.hex_1b.Def_ToTuring_Lib_Nat1b
import Definitions.hex_cf.hex_56.Def_ToTuring_Lib_Nat2
import Definitions.hex_6b.hex_10.Def_CountKSatRate_Pad
import Theorems.hex_9d.hex_5a.Thm_PaddedDescent_pad_append

set_option autoImplicit false
section
open CountKSatRate CountKSatRate.Pad
open Groundwork PaddedDescent Turing
variable {e : List Bool → ℕ} {B : List Bool × List Unit → List Bool}

theorem CountKSatRate.Pad.pad_append (k : ℕ) : pad k ++ pad k = pad (k + 1) := by sorry
