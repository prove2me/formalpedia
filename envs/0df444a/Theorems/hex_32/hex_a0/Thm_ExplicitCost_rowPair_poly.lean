-- Prove2me | Theorems.hex_32.hex_a0.Thm_ExplicitCost_rowPair_poly
-- name    : ExplicitCost.rowPair_poly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:17:51.215889+00:00
-- url     : https://prove2.me/theorems/32a0c40f-a478-4749-910d-1c98a331daf8
-- title:
--   Explicit Cost: row Pair poly
-- statement:
--   Ψ_{a,a'}.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolyProcedure.lean#L32-L34
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolyProcedure.lean#L32-L34

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_98.hex_09.Def_CountedRecursion_PolyQueries
import Definitions.hex_b2.hex_72.Def_CountedRecursion_PolyRules
import Definitions.hex_cf.hex_e5.Def_ExplicitCost_Poly
import Definitions.hex_25.hex_85.Def_Printed_HandOver
import Mathlib.Tactic
import Definitions.hex_ca.hex_c1.Def_CountedRecursion_PolyProcedure
set_option autoImplicit false
section
section
open ExplicitCost
open Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.CertGridG Eight Eight.SecNetworks QueryMachines Printed

theorem ExplicitCost.rowPair_poly : rowPair.PolyTimeSteps := by sorry
