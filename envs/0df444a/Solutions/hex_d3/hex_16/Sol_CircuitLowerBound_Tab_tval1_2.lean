-- Prove2me | solution 2 for CircuitLowerBound.Tab.tval1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:55:49.588924+00:00
-- url     : https://prove2.me/submissions/f841bffa-21c9-4dd1-8103-ecfd1fe6b5cd

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_2f.Def_CircuitLowerBound_Tab_Frame
import Mathlib.Tactic
import Definitions.hex_fd.hex_7a.Def_CircuitLowerBound_Tab_Table
set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.Tab
open ENP Turing
variable (N : TM2ComputableAux Bool Bool)
variable {N}
set_option maxHeartbeats 120000
theorem solution (b t : ℕ) : tval b t 1 = t := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
