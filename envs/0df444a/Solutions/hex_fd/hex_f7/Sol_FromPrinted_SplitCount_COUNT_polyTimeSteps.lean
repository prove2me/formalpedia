-- Prove2me | solution 1 for FromPrinted.SplitCount.COUNT_polyTimeSteps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:47:46.818909+00:00
-- url     : https://prove2.me/submissions/52f9fa2e-7c2d-4ac0-90e7-4af4470cfd8b

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7d.hex_61.Def_FromPrinted_CountDefs
import Definitions.hex_bb.hex_4e.Def_Printed_End
import Definitions.hex_e8.hex_41.Def_SplitCount_StepOne
import Definitions.hex_06.hex_0b.Def_SplitCount_Main
import Definitions.hex_13.hex_51.Def_SplitCount_Tree
import Definitions.hex_c1.hex_d5.Def_SplitCount_Suffices
import Definitions.hex_c5.hex_80.Def_SplitCount_Cert
import Definitions.hex_fd.hex_df.Def_SplitCount_Host
import Definitions.hex_a9.hex_69.Def_CountKSat_Host
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_75.hex_6e.Def_CountKSat_EndLemmas
import Definitions.hex_aa.hex_6c.Def_Eight_SecPseudocode_Levels
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Mathlib.Tactic
import Definitions.hex_d9.hex_49.Def_FromPrinted_Count
import Theorems.hex_12.hex_fb.Thm_Exits_stClique
import Theorems.hex_d0.hex_c8.Thm_Printed_firstLine_poly
import Theorems.hex_58.hex_cf.Thm_Printed_onFormula_poly
import Theorems.hex_e3.hex_42.Thm_Printed_stClique
import Theorems.hex_83.hex_6b.Thm_Printed_stGroupingPoly


set_option autoImplicit false
section
section
open SplitCount
open FromPrinted FromPrinted.SplitCount
open Groundwork Groundwork.Prog Paper CountKSat Eight Eight.ViaGrouping Occ
open scoped NNReal
namespace FromPrinted.SplitCount
theorem _root_.solution (ℓ : ℕ) : PolyTimeSteps (Printed.COUNT ℓ) :=
  Printed.firstLine_poly (Printed.onFormula_poly _ 3 _ (Printed.stGroupingPoly _ _ _ (Printed.stClique ℓ).1))
end FromPrinted.SplitCount
