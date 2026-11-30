-- Prove2me | Theorems.hex_34.hex_04.Thm_Groundwork_Decode_slotDec_slot
-- name    : Groundwork.Decode.slotDec_slot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:38:12.415351+00:00
-- url     : https://prove2.me/theorems/3404f8d6-343b-4fba-876d-ef9ac4ff1b13
-- title:
--   Decode: slot Dec slot
-- statement:
--   The Decode construction uses the slot Dec slot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Decode.lean#L76-L82
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Decode.lean#L76-L82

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

theorem Groundwork.Decode.slotDec_slot {n : ℕ} (o : Option (Lit n)) : slotDec (slot o) = o.map fun l => (l.1.val, l.2) := by sorry
