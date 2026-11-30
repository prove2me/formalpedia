-- Prove2me | solution 1 for CountedInstance.theRecursionMeetsTheHypothesis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T15:37:39.64942+00:00
-- url     : https://prove2.me/submissions/2a550c49-a5ba-488b-b1de-0a6a1ec1e048

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e3.hex_84.Def_CountedInstanceStatement
import Definitions.hex_97.hex_92.Def_CountedInstance_Pairs
import Definitions.hex_0b.hex_47.Def_CountedToPadded_GenLevels
import Definitions.hex_81.hex_35.Def_PiecesCounted_Half
import Definitions.hex_ee.hex_c0.Def_PiecesCounted_Assume
import Definitions.hex_26.hex_d4.Def_CountedRecursion_Main
import Definitions.hex_14.hex_dd.Def_CountedInstance_Main
import Theorems.hex_4a.hex_57.Thm_CountedInstance_theRecursionMeetsTheHypothesisFrom
import Theorems.hex_7e.hex_26.Thm_CliqueLevels_solvesGrowsWithTheConstant
import Theorems.hex_66.hex_92.Thm_CountedInstance_thePairsMeetTheClauses
import Theorems.hex_69.hex_d9.Thm_ExplicitCost_recursionSolves
import Theorems.hex_d6.hex_9b.Thm_GeneralPieces_mayAssume
import Theorems.hex_aa.hex_f3.Thm_PiecesCounted_halfPieces
import Theorems.hex_bc.hex_99.Thm_PiecesCounted_mayAssume


set_option autoImplicit false
section
section
open CountedInstance
open Groundwork QueryMachines Printed ExplicitCost
namespace CountedInstance
theorem _root_.solution : TheRecursionMeetsTheHypothesis :=
  theRecursionMeetsTheHypothesisFrom PiecesCounted.halfPieces PiecesCounted.mayAssume recursionSolves CliqueLevels.solvesGrowsWithTheConstant thePairsMeetTheClauses
end CountedInstance
