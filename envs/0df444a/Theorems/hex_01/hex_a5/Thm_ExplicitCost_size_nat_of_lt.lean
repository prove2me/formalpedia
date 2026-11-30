-- Prove2me | Theorems.hex_01.hex_a5.Thm_ExplicitCost_size_nat_of_lt
-- name    : ExplicitCost.size_nat_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:26:47.267343+00:00
-- url     : https://prove2.me/theorems/01a5ecc8-6ce1-4d0e-b54d-168bed4ffcf2
-- title:
--   Explicit Cost: size nat of lt
-- statement:
--   A number below 2^k has size at most k + 1.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/ParentSize.lean#L42-L44
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/ParentSize.lean#L42-L44

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2e.hex_fe.Def_CountedRecursion_CallParts
import Definitions.hex_7d.hex_97.Def_ClauseBound_Gen_RateAux
import Mathlib.Tactic
import Definitions.hex_9f.hex_31.Def_CountedRecursion_ParentSize
set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed

theorem ExplicitCost.size_nat_of_lt {n k : ℕ} (h : n < 2 ^ k) : size n ≤ k + 1 := by sorry
