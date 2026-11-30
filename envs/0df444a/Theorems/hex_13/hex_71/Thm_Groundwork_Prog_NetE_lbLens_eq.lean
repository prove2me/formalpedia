-- Prove2me | Theorems.hex_13.hex_71.Thm_Groundwork_Prog_NetE_lbLens_eq
-- name    : Groundwork.Prog.NetE.lbLens_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:58:30.437806+00:00
-- url     : https://prove2.me/theorems/13719be0-0196-41ab-a54e-aa220702fddc
-- title:
--   Net E: lb Lens eq
-- statement:
--   The Net E construction uses the lb Lens eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/NetVal.lean#L144-L148
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/NetVal.lean#L144-L148

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7d.hex_cf.Def_StepMachines_Prog_NetProg
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
set_option autoImplicit false
section
open Groundwork
open Finset
open Groundwork.Prog Groundwork.Prog.NetE
variable {C : Type} {K g : ℕ} (Np : PNet C)

theorem Groundwork.Prog.NetE.lbLens_eq (c : C) (x G G' : ℕ) :
    lbLens K g Np c x G G' = (prsF K x G G' : List (Fin g × Fin g)).map fun p => Np.cap c p.1.val p.2.val := by sorry
