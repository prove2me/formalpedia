-- Prove2me | Theorems.hex_17.hex_df.Thm_ThmCount_sqrt_sqrt_eq
-- name    : ThmCount.sqrt_sqrt_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:09:55.884006+00:00
-- url     : https://prove2.me/theorems/17dfc965-c91d-4ce4-96a2-ff53f4c593e3
-- title:
--   Thm Count: sqrt sqrt eq
-- statement:
--   The fourth root, written with two square roots.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/ThmCount/Rates.lean#L31-L33
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/ThmCount/Rates.lean#L31-L33

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_06.hex_ca.Def_ThmCount_Defs
import Definitions.hex_a2.hex_3c.Def_Wrap_Arith
import Definitions.hex_a7.hex_9f.Def_Wrap_ArithRate
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Mathlib.Tactic
import Definitions.hex_e7.hex_99.Def_ThmCount_Rates
set_option autoImplicit false
section
section
open ThmCount

theorem ThmCount.sqrt_sqrt_eq {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by sorry
