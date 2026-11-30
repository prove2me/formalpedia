-- Prove2me | Theorems.hex_02.hex_39.Thm_QueryMachines_Bridge_Proof_cmp_poly
-- name    : QueryMachines.Bridge.Proof.cmp_poly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T19:24:26.492126+00:00
-- url     : https://prove2.me/theorems/0239cf23-d849-4023-ba82-45b09047f2c7
-- title:
--   Proof: cmp poly
-- statement:
--   The comparison is polynomial-time: the states of the fold are at most three times as long as the
--   input, and six more.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/Compare.lean#L208-L225
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/Compare.lean#L208-L225

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_bc.hex_a8.Def_ToTuring_PolyT
import Definitions.hex_87.hex_77.Def_ToTuring_Closure_Fold
import Definitions.hex_2b.hex_3b.Def_ToTuring_Lib_List1b
import Definitions.hex_5c.hex_1b.Def_ToTuring_Lib_Nat1b
import Definitions.hex_15.hex_f7.Def_ToTuring_Lib_Bool
import Definitions.hex_87.hex_9e.Def_CountedToPadded_Compare
set_option autoImplicit false
section
section
open QueryMachines QueryMachines.Bridge QueryMachines.Bridge.Proof
open Turing Groundwork Groundwork.TM Groundwork.PolyT

theorem QueryMachines.Bridge.Proof.cmp_poly : PolyT cmp := by sorry
