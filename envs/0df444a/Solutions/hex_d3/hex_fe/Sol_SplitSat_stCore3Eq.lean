-- Prove2me | solution 1 for SplitSat.stCore3Eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T09:24:22.403409+00:00
-- url     : https://prove2.me/submissions/ef2c1919-bbe6-4f74-8f31-9626af2cb312

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d1.hex_4e.Def_SplitSat_Defs
import Definitions.hex_0d.hex_c8.Def_SplitSat_Leaf
import Definitions.hex_08.hex_22.Def_ThreeSatPrinted_ThmEveryDelta
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine
import Definitions.hex_a2.hex_58.Def_WidthK_Top_Poly
import Definitions.hex_a7.hex_41.Def_SparsifyWidthK_Poly_Sparsify
import Definitions.hex_c1.hex_64.Def_Eight_ViaGrouping_Alg
import Mathlib.Tactic
import Definitions.hex_b7.hex_b6.Def_SplitSat_Procedure

set_option autoImplicit false
section
section
open SplitSat
open Groundwork Groundwork.Prog Groundwork.Sparsify WidthK.Prog UniformInK Paper Eight Eight.ViaGrouping GraphProblems
namespace SplitSat
theorem _root_.solution : StCore3Eq := fun _ _ => rfl
end SplitSat
