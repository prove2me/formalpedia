-- Prove2me | solution 2 for Eight.ViaGrouping.exponent_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:03.797599+00:00
-- url     : https://prove2.me/submissions/c99e7eea-1803-4c55-9b04-939e3ec39cfd

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_83.hex_8b.Def_Eight_ViaGrouping_Search
import Definitions.hex_cd.hex_25.Def_StepMachines_Math_RebalanceArith
import Mathlib.Tactic
import Definitions.hex_3b.hex_6f.Def_Eight_ViaGrouping_Main
import Theorems.hex_b5.hex_39.Thm_SingleBitPieces_exponent_eq

set_option autoImplicit false
section
section
open Eight Eight.ViaGrouping
open Groundwork Groundwork.Prog Groundwork.Prog.NetE Finset Stepped Eight.SecNetworks
open Cost
theorem solution (e U g P K : ℝ) : e * U + (e + 2) * (g * P) / K = e * (U + g * P / K) + 2 * (g * P) / K := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
