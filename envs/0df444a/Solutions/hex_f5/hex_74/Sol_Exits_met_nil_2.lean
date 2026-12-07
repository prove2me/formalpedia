-- Prove2me | solution 2 for Exits.met_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:47:01.15237+00:00
-- url     : https://prove2.me/submissions/f1144556-dd4c-4030-81d8-13625b94f2bb

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4b.hex_2f.Def_Exits_Defs
import Definitions.hex_7a.hex_2b.Def_Exits_Tested
set_option autoImplicit false
section
section
open Exits
open Groundwork Groundwork.Stepped
variable {α β γ τ ν : Type}
theorem solution (f : γ → τ → γ) (stop : γ → Bool) (c : γ) : met f stop c [] = [] := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
