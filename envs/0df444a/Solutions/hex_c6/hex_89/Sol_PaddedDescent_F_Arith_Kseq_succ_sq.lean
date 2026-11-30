-- Prove2me | solution 1 for PaddedDescent.F.Arith.Kseq_succ_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T00:49:51.752823+00:00
-- url     : https://prove2.me/submissions/7a9fc15c-b983-4d7c-93be-635d9e34709e

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2d.hex_db.Def_PaddedDescent_Seq
import Definitions.hex_18.hex_62.Def_PaddedDescent_F_ArithLevel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_b4.hex_a7.Def_PaddedDescent_F_ArithInv
import Theorems.hex_7c.hex_a1.Thm_PaddedDescent_Kseq_succ_eq_sq


set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Arith
open Groundwork.Prog (nRect)
namespace PaddedDescent.F.Arith
theorem _root_.solution (j : ℕ) : Kseq (j + 1) ^ 2 = gseq j ^ 4 := by
  rw [Kseq_succ_eq_sq]; ring
end PaddedDescent.F.Arith
