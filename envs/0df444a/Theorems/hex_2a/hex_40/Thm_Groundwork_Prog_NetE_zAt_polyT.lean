-- Prove2me | Theorems.hex_2a.hex_40.Thm_Groundwork_Prog_NetE_zAt_polyT
-- name    : Groundwork.Prog.NetE.zAt_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T19:48:29.251674+00:00
-- url     : https://prove2.me/theorems/2a403e7d-94bb-44d2-97de-7b3c2f6d59db
-- title:
--   Net E: z At poly T
-- statement:
--   The Net E construction uses the z At poly T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/Poly/NetFun.lean#L120-L122
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/Poly/NetFun.lean#L120-L122

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_86.hex_b4.Def_ToTuring_Poly_Spec
import Definitions.hex_06.hex_23.Def_ToTuring_Lib_Int
import Definitions.hex_7d.hex_cf.Def_StepMachines_Prog_NetProg
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
set_option autoImplicit false
section
section
open Groundwork Groundwork.Prog Groundwork.Prog.NetE
variable {α β : Type} [Enc α] [Enc β]
variable (K g : ℕ)
variable {C : Type} [Enc C] {Np : PNet C}
variable (h : Np.Keeps)
include h

theorem Groundwork.Prog.NetE.zAt_polyT {c : α → C} {x G a : α → ℕ} {z : α → List Bool} (hc : PolyT c) (hx : PolyT x) (hG : PolyT G)
    (hz : PolyT z) (ha : PolyT a) : PolyT fun t => zAt K g Np (c t) (x t) (G t) (z t) (a t) := by sorry
