-- Prove2me | solution 2 for GeneralPieces.Group.cls_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:34.255847+00:00
-- url     : https://prove2.me/submissions/2d5f531c-fde9-479f-a0a9-2d8eafeee48b

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_09.hex_9a.Def_GeneralPieces_Defs
import Definitions.hex_d7.hex_e2.Def_ClauseBound_Group_Grouping
import Definitions.hex_44.hex_84.Def_GeneralPieces_Group_CaseII
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Group
open Finset ClauseBound.Group ClauseBound.Group.Grouping
variable {K n : ℕ}
theorem solution (e : Equiv.Perm (Fin (K * n))) (γ : Fin K) : cls e γ = ({a | chi0 (e a) = γ} : Finset (Fin (K * n))) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
