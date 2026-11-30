-- Prove2me | Theorems.hex_21.hex_f4.Thm_ClauseBound_Inst_Half_Fact_deltaF_eq
-- name    : ClauseBound.Inst.Half.Fact.deltaF_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:39:53.652038+00:00
-- url     : https://prove2.me/theorems/21f45a32-a63c-43b9-b8f9-5ca824f0792f
-- title:
--   Fact: delta F eq
-- statement:
--   The number of all partitions of 0, …, 4h.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/HalfFact.lean#L29-L30
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/HalfFact.lean#L29-L30

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f0.hex_dd.Def_ClauseBound_Inst_HalfIfc
import Definitions.hex_06.hex_ab.Def_ClauseBound_Inst_HalfFact
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half
open Groundwork Groundwork.Prog PaddedDescent.F ClauseBound.Alg Finset
open ClauseBound.Inst.Half.Fact

theorem ClauseBound.Inst.Half.Fact.deltaF_eq (h : ℕ) : deltaF h = ∑ E ∈ range (4 * h + 1), Partitions.p E := by sorry
