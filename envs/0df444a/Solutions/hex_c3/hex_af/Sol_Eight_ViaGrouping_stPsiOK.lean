-- Prove2me | solution 1 for Eight.ViaGrouping.stPsiOK
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:04:22.945704+00:00
-- url     : https://prove2.me/submissions/4baa4bf4-425c-4f53-8b1f-2d28d81caf38

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ac.hex_8d.Def_Eight_ViaGrouping_GridPsiDefs
import Definitions.hex_73.hex_c4.Def_Eight_ViaGrouping_LevelDefs
import Definitions.hex_1c.hex_46.Def_Eight_SecLevel_GridWords
import Definitions.hex_77.hex_ba.Def_Eight_SecCrossing_Cert
import Definitions.hex_b1.hex_a6.Def_Eight_Level_Presents
import Definitions.hex_99.hex_09.Def_Eight_Level_Cert
import Mathlib.Tactic
import Definitions.hex_d2.hex_23.Def_Eight_ViaGrouping_GridPsi
import Theorems.hex_2a.hex_c0.Thm_Eight_ViaGrouping_stGridPsi

set_option autoImplicit false
section
section
open Eight Eight.ViaGrouping
open Finset Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet ClauseBound.Alg.GridPresents Stepped Eight.SecNetworks Eight.Level
namespace Eight.ViaGrouping
theorem _root_.solution (g : ℕ) (tr : Bool) : StPsiOK g tr (gridPsi g tr) := fun lam y Rm hlam _ a b hab z hz z' hz' => stGridPsi g tr lam y Rm hlam a b hab z hz z' hz'
end Eight.ViaGrouping
