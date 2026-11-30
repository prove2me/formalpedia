-- Prove2me | Theorems.hex_1a.hex_f4.Thm_ClauseBound_Inst_Half_length_labs
-- name    : ClauseBound.Inst.Half.length_labs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:38:26.064059+00:00
-- url     : https://prove2.me/theorems/1af46d3e-33ce-4bce-b626-7c41983fce87
-- title:
--   Half: length labs
-- statement:
--   The number of labels is the number of terms of the expansion: Σ_j p(s + j) row-wise and Σ_j p(2h
--   − s − j) column-wise.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/HalfLabs.lean#L119-L131
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/HalfLabs.lean#L119-L131

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f0.hex_dd.Def_ClauseBound_Inst_HalfIfc
import Definitions.hex_c5.hex_aa.Def_StepMachines_Prog_Chunks
import Definitions.hex_43.hex_3c.Def_ClauseBound_Inst_HalfLabs
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half
open Finset Groundwork PaddedDescent.F ClauseBound.Part Partitions
open Labs

theorem ClauseBound.Inst.Half.length_labs {h : ℕ} {s : ℤ} (hs : |s| ≤ 2 * h) (tr : Bool) :
    (labs (allTab (4 * h)) tr h s).length = bif tr then Rcol h s else Rrow h s := by sorry
