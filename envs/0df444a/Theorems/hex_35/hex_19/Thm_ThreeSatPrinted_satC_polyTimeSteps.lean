-- Prove2me | Theorems.hex_35.hex_19.Thm_ThreeSatPrinted_satC_polyTimeSteps
-- name    : ThreeSatPrinted.satC_polyTimeSteps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T05:34:30.792695+00:00
-- url     : https://prove2.me/theorems/35198675-9dc7-4a98-b0e6-02ca2be60fea
-- title:
--   Three Sat Printed: sat C poly Time Steps
-- statement:
--   The steps of `satC τ Mc` are polynomial time if those of `Mc` are, for every τ.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/ThreeSatPrinted/ThmEveryDelta.lean#L50-L52
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/ThreeSatPrinted/ThmEveryDelta.lean#L50-L52

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ed.hex_7e.Def_ThreeSatPrinted_Defs
import Definitions.hex_36.hex_b2.Def_Eight_SecProof_Proof
import Definitions.hex_d6.hex_78.Def_Eight_Level_SecPseudocode
import Definitions.hex_eb.hex_83.Def_ThmEveryDeltaStatement
import Definitions.hex_ce.hex_ba.Def_ThreeSatOnTree_ThmEveryDelta
import Definitions.hex_c1.hex_64.Def_Eight_ViaGrouping_Alg
import Definitions.hex_a2.hex_58.Def_WidthK_Top_Poly
import Definitions.hex_80.hex_e6.Def_WidthK_Poly_Decode
import Definitions.hex_a7.hex_41.Def_SparsifyWidthK_Poly_Sparsify
import Mathlib.Tactic.Positivity
import Definitions.hex_08.hex_22.Def_ThreeSatPrinted_ThmEveryDelta
set_option autoImplicit false
section
section
open ThreeSatPrinted
open Groundwork Groundwork.Prog Groundwork.Prog.SatTopK WidthK.Prog UniformInK Paper Eight ThreeSatOnTree

theorem ThreeSatPrinted.satC_polyTimeSteps (τ : ℕ) {Mc : StepMachine Formula ℤ} (hMc : PolyTimeSteps Mc) : PolyTimeSteps (satC τ Mc) := by sorry
