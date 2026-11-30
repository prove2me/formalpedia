-- Prove2me | Theorems.hex_12.hex_08.Thm_PaddedDescent_kseq_closed
-- name    : PaddedDescent.kseq_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:40:07.372476+00:00
-- url     : https://prove2.me/theorems/12088247-e168-4221-989f-315615521f4f
-- title:
--   Padded Descent: kseq closed
-- statement:
--   The closed form: k_j + 2j + 96 = 104·2^j.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/Seq.lean#L27-L30
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/Seq.lean#L27-L30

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

theorem PaddedDescent.kseq_closed (j : ℕ) : kseq j + 2 * j + 96 = 104 * 2 ^ j := by sorry
