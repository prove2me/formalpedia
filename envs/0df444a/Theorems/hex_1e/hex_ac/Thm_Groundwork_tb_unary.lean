-- Prove2me | Theorems.hex_1e.hex_ac.Thm_Groundwork_tb_unary
-- name    : Groundwork.tb_unary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:19:25.035181+00:00
-- url     : https://prove2.me/theorems/1eac311a-651c-441b-a7e1-6c4225cccf37
-- title:
--   Groundwork: tb unary
-- statement:
--   The Groundwork construction uses the tb unary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/Poly/Digits.lean#L38-L39
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/Poly/Digits.lean#L38-L39

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Definitions.hex_0d.hex_26.Def_StepMachines_Prog_GridDefs
import Definitions.hex_1a.hex_22.Def_ToTuring_Poly_Digits
set_option autoImplicit false
section
section
open Groundwork
variable {α : Type} [Enc α]

theorem Groundwork.tb_unary {f : α → ℕ} (hf : Unary f) : Unary fun a => Prog.tb (f a) := by sorry
