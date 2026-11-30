-- Prove2me | Theorems.hex_17.hex_b3.Thm_Enumerate_stNamed
-- name    : Enumerate.stNamed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:37:19.572601+00:00
-- url     : https://prove2.me/theorems/17b3e1ca-f1d8-4bd1-bb5e-39eb7bebe6e7
-- title:
--   Enumerate: st Named
-- statement:
--   **Lemma 4 as worded, with the list named.** One machine of Mathlib for all ε; for every ε > 0 it
--   prints, «in time 2^{εn} times a polynomial in n», the code of the list of the formulas which the
--   walk with the parameter 2^(4s+17), s = s(ε), produces, in that order; and that walk is an
--   enumeration for ε and M(ε).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Enumerate/Named.lean#L113-L113
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Enumerate/Named.lean#L113-L113

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_86.hex_f6.Def_Enumerate_Defs
import Definitions.hex_b7.hex_1c.Def_Enumerate_Enumeration
import Definitions.hex_ba.hex_8c.Def_SparsificationLemma_Mach_Full
import Definitions.hex_5e.hex_73.Def_SparsificationLemma_Mach_LemSparsification
import Definitions.hex_e1.hex_dc.Def_SparsificationLemma_Mach_Len
import Definitions.hex_85.hex_1f.Def_SparsificationLemma_Mach_Main
import Definitions.hex_c1.hex_0f.Def_UniformInK_Top_Leaves
import Definitions.hex_c1.hex_0f.Def_UniformInK_Top_Leaves
import Definitions.hex_3f.hex_52.Def_UniformInK_Top_Budget
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_6e.hex_32.Def_Enumerate_Named
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
open Enumerate
open Finset Groundwork Groundwork.Prog Groundwork.Stepped Groundwork.Sparsify WidthK WidthK.Prog CountKSat CountKSatRate UniformInK PaddedDescent SparsificationLemma SparsificationLemma.Geo SparsificationLemma.Mach Turing

theorem Enumerate.stNamed : StNamed := by sorry
