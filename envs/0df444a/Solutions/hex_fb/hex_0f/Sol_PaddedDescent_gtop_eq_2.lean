-- Prove2me | solution 2 for PaddedDescent.gtop_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:52.797102+00:00
-- url     : https://prove2.me/submissions/62d37453-76f4-4af7-9c71-cfaed2ad5fcb

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_00.hex_19.Def_PaddedDescent_Params
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Definitions.hex_2d.hex_db.Def_PaddedDescent_Seq
set_option autoImplicit false
section
section
open PaddedDescent
theorem solution (s : ℕ) : gtop s = 3 * Ktop s ^ 8 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
