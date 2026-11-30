-- Prove2me | Theorems.hex_25.hex_4c.Thm_Eight_Width_splitN_polyT
-- name    : Eight.Width.splitN_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T21:01:33.823839+00:00
-- url     : https://prove2.me/theorems/254c6646-3f94-4134-bd5e-5420e3be3f34
-- title:
--   Width: split N poly T
-- statement:
--   The Width construction uses the split N poly T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/Cor/WidthProg.lean#L101-L107
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/Cor/WidthProg.lean#L101-L107

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4c.hex_46.Def_Eight_Cor_Width
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Mathlib.Tactic
import Definitions.hex_a3.hex_77.Def_Eight_Cor_WidthProg
set_option autoImplicit false
section
section
open Eight Eight.Width
open Groundwork Groundwork.Prog CountKSat

theorem Eight.Width.splitN_polyT : PolyT fun p : ℕ × Fml => splitN p.1 p.2 := by sorry
