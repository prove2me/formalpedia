-- Prove2me | Theorems.hex_3a.hex_ad.Thm_Groundwork_Prog_NetE_stLen_le
-- name    : Groundwork.Prog.NetE.stLen_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:58:05.851231+00:00
-- url     : https://prove2.me/theorems/3aad7e7a-6db0-4ae6-a737-9de07d85f3a1
-- title:
--   Net E: st Len le
-- statement:
--   The Net E construction uses the st Len le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/NetRun.lean#L62-L67
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/NetRun.lean#L62-L67

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7d.hex_cf.Def_StepMachines_Prog_NetProg
import Definitions.hex_9f.hex_e0.Def_StepMachines_Prog_NetRun
set_option autoImplicit false
section
open Groundwork Groundwork.Prog Groundwork.Prog.NetE
open Finset Stepped
variable {C : Type} (K g : ℕ) (Np : PNet C)
variable {K g Np} {c : C} {N : Network (Fin g) (List Bool) (List Bool)} {P B t S : ℕ}

theorem Groundwork.Prog.NetE.stLen_le (hN : Np.Presents c N t S) (hS : N.Sized P B) {x G m : ℕ}
    (hm : (members K g x G).length ≤ m) : stLen K g Np c x G ≤ P * m := by sorry
