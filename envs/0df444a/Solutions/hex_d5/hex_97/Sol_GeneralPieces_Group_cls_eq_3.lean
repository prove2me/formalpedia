-- Prove2me | solution 3 for GeneralPieces.Group.cls_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:06.191265+00:00
-- url     : https://prove2.me/submissions/0b496a04-0fd1-4241-8b92-306339eae53c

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
