-- Prove2me | Theorems.hex_18.hex_ce.Thm_ExplicitCost_hLam_unary
-- name    : ExplicitCost.hLam_unary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:10:54.627211+00:00
-- url     : https://prove2.me/theorems/18ce111c-757b-49ae-bd07-1310e21e12a9
-- title:
--   Explicit Cost: h Lam unary
-- statement:
--   λ is given in unary.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolySolverData.lean#L31-L31
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolySolverData.lean#L31-L31

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ac.hex_47.Def_CountedRecursion_SolverDefs
import Definitions.hex_98.hex_09.Def_CountedRecursion_PolyQueries
import Definitions.hex_6c.hex_c5.Def_ClauseBound_Alg_CertLevel
import Mathlib.Tactic
import Definitions.hex_ed.hex_5d.Def_CountedRecursion_PolySolverData
set_option autoImplicit false
section
section
open ExplicitCost
open Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.CertGridG Eight Eight.SecNetworks QueryMachines Printed
variable {α : Type} [Enc α]

theorem ExplicitCost.hLam_unary {h : α → Head} (hh : PolyT h) : Unary fun x => hLam (h x) := by sorry
