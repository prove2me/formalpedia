-- Prove2me | Theorems.hex_31.hex_76.Thm_VariableBound_Count_modZ_polyT
-- name    : VariableBound.Count.modZ_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:50:11.800117+00:00
-- url     : https://prove2.me/theorems/3176b369-b291-40dc-a2a7-be980e9ec443
-- title:
--   Count: mod Z poly T
-- statement:
--   The remainder of an integer modulo a natural number is polynomial-time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Count/Cert.lean#L53-L58
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Count/Cert.lean#L53-L58

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_0d.hex_90.Def_VariableBound_Count_Defs
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_8f.hex_78.Def_VariableBound_Count_Cert
set_option autoImplicit false
section
section
open VariableBound VariableBound.Count
open Groundwork Groundwork.Prog PaddedDescent.F ClauseBound.Alg AppVariables VariableBound.Net
variable {α : Type} [Enc α]

theorem VariableBound.Count.modZ_polyT {a : α → ℤ} {b : α → ℕ} (ha : PolyT a) (hb : PolyT b) : PolyT fun x => a x % (b x : ℤ) := by sorry
