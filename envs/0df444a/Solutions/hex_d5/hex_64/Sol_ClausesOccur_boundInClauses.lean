-- Prove2me | solution 1 for ClausesOccur.boundInClauses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:51:15.117377+00:00
-- url     : https://prove2.me/submissions/6c368781-27ce-4aad-b456-30fc49003364

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_86.hex_fe.Def_OccurM_TiedDefs
import Definitions.hex_8f.hex_5d.Def_OccurM_Arith
import Definitions.hex_b1.hex_07.Def_OccurM_Top
import Definitions.hex_d0.hex_68.Def_GeneralPieces_Main
import Definitions.hex_27.hex_7f.Def_GeneralPieces_Tied_Bound
import Definitions.hex_fc.hex_1b.Def_GeneralPieces_Num_PartD
import Definitions.hex_72.hex_63.Def_GeneralPieces_Num_Asymptotic
import Definitions.hex_a6.hex_58.Def_OccurM_Main
import Theorems.hex_cf.hex_88.Thm_ClausesOccur_countsFromPieces
import Theorems.hex_34.hex_a1.Thm_ClausesOccur_boundInClausesFrom
import Theorems.hex_8c.hex_0e.Thm_AppRunningTime_thmHalfPieces
import Theorems.hex_26.hex_a4.Thm_GeneralPieces_thmHalfPieces


set_option autoImplicit false
section
section
open ClausesOccur
open Turing MainTheoremForms
namespace ClausesOccur
theorem _root_.solution : BoundInClauses := boundInClausesFrom AppRunningTime.thmHalfPieces countsFromPieces
end ClausesOccur
