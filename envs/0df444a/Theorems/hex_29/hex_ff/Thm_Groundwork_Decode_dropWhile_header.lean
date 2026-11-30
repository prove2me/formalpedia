-- Prove2me | Theorems.hex_29.hex_ff.Thm_Groundwork_Decode_dropWhile_header
-- name    : Groundwork.Decode.dropWhile_header
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:38:15.674822+00:00
-- url     : https://prove2.me/theorems/29ff5ffe-c528-4ef8-ba30-f74337b13792
-- title:
--   Decode: drop While header
-- statement:
--   The Decode construction uses the drop While header property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Decode.lean#L133-L137
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Decode.lean#L133-L137

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ea.hex_61.Def_ThreeSatStatement
import Definitions.hex_c5.hex_aa.Def_StepMachines_Prog_Chunks
import Mathlib.Data.Nat.Size
import Definitions.hex_bb.hex_ad.Def_StepMachines_Math_Formula
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
set_option autoImplicit false
section
open Groundwork Groundwork.Decode
open Sat3

theorem Groundwork.Decode.dropWhile_header (n : ℕ) (l : List Bool) :
    (List.replicate n true ++ false :: l).dropWhile id = false :: l := by sorry
