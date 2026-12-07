-- Prove2me | solution 2 for FreeCode.dropWhile_header
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:46:52.913675+00:00
-- url     : https://prove2.me/submissions/3155572f-5308-4cdc-9c25-d59ec2e44875

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3f.hex_81.Def_FreeCode_Defs
import Definitions.hex_9f.hex_4f.Def_FreeCode_Code
import Mathlib.Tactic
import Definitions.hex_26.hex_0e.Def_FreeCode_Reader
import Theorems.hex_29.hex_ff.Thm_Groundwork_Decode_dropWhile_header
import Theorems.hex_fd.hex_6b.Thm_Groundwork_PolyT_dropWhile
attribute [local fun_prop] Groundwork.PolyT.dropWhile


set_option autoImplicit false
section
section
section
open FreeCode
open Groundwork Groundwork.Prog Groundwork.Decode
open Sat3 (Lit CNF slot)
theorem solution (n : ℕ) (l : List Bool) : (List.replicate n true ++ false :: l).dropWhile id = false :: l := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
