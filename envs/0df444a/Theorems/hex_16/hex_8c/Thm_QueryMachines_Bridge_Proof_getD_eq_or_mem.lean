-- Prove2me | Theorems.hex_16.hex_8c.Thm_QueryMachines_Bridge_Proof_getD_eq_or_mem
-- name    : QueryMachines.Bridge.Proof.getD_eq_or_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:57:45.666399+00:00
-- url     : https://prove2.me/theorems/168cca70-d446-4917-aa32-8f091abf89c2
-- title:
--   Proof: get D eq or mem
-- statement:
--   An entry of a list with a value to fall back on is that value or stands in the list.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/Tables.lean#L52-L55
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/Tables.lean#L52-L55

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8d.hex_a2.Def_CountedToPadded_Defs
import Definitions.hex_19.hex_0b.Def_ToTuring_Poly_IsPoly
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_0c.hex_7b.Def_PaddedDescent_F_CertNet
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_48.hex_f3.Def_CountedToPadded_Tables
set_option autoImplicit false
section
section
open QueryMachines QueryMachines.Bridge QueryMachines.Bridge.Proof
open Groundwork Groundwork.Prog Groundwork.PolyT PaddedDescent.F ClauseBound.Alg Printed

theorem QueryMachines.Bridge.Proof.getD_eq_or_mem {γ : Type} (l : List γ) (i : ℕ) (d : γ) : l.getD i d = d ∨ l.getD i d ∈ l := by sorry
