-- Prove2me | solution 1 for ExplicitCost.qF_widen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:22:35.932547+00:00
-- url     : https://prove2.me/submissions/6776b49e-524f-40f6-9464-95fbaac4774a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ab.hex_af.Def_ExplicitCost_EntryDefs
import Definitions.hex_76.hex_95.Def_ExplicitCost_Mirror
import Mathlib.Tactic
import Definitions.hex_1e.hex_c7.Def_ExplicitCost_SameRuns
import Theorems.hex_71.hex_3a.Thm_ExplicitCost_kOf_widen
import Theorems.hex_5a.hex_4f.Thm_ExplicitCost_gOf_widen
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
attribute [local fun_prop] Groundwork.PolyT.map



set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed
variable (K g : ℕ)
namespace ExplicitCost
theorem _root_.solution (u : (X0 NetInput × ℕ) × ℕ) :
    qF (kOf (widen₂ K g u).1.1) (gOf (widen₂ K g u).1.1) askedData.under.toPaperNetwork (widen₂ K g u) = Prod.map (widenC K g) id (qF K g asked.under.toPaperNetwork u) := by
  change qF (kOf (widen K g u.1.1)) (gOf (widen K g u.1.1)) _ _ = _
  rw [kOf_widen, gOf_widen]
  rfl
end ExplicitCost
