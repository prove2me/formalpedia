-- Prove2me | solution 3 for Exits.met_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:48:05.131897+00:00
-- url     : https://prove2.me/submissions/0af729a9-aac3-45a6-b6e9-798e91bc1201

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold met; try unfold stop; first | rfl | simp_all | ring | omega | grind | aesop)
