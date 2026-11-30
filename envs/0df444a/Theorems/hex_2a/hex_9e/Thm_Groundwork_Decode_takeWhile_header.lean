-- Prove2me | Theorems.hex_2a.hex_9e.Thm_Groundwork_Decode_takeWhile_header
-- name    : Groundwork.Decode.takeWhile_header
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:33:00.513696+00:00
-- url     : https://prove2.me/theorems/2a9e2bea-36ec-4603-8879-9f167e78dd00
-- title:
--   Decode: take While header
-- statement:
--   The Decode construction uses the take While header property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Decode.lean#L127-L131
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Decode.lean#L127-L131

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

theorem Groundwork.Decode.takeWhile_header (n : ℕ) (l : List Bool) :
    (List.replicate n true ++ false :: l).takeWhile id = List.replicate n true := by sorry
