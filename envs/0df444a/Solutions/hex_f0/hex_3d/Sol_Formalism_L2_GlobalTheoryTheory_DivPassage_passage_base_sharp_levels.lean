-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage.passage_base_sharp_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:39:14.238391+00:00
-- url     : https://prove2.me/submissions/84a2a444-8dcd-48f8-a331-a8e73e93660c

import Definitions.hex_71.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassage
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
import Definitions.hex_0c.hex_80.Def_Lemmata_GeneralBFactThirdAlt_Imports
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Theorems.hex_6b.hex_a9.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_passage_from_levels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.L2.Indef
namespace Formalism.L2.GlobalTheoryTheory.DivPassage
theorem _root_.solution : PassageAtBaseSharpLevels := by
  intro K _ _ _ _ E _ _ Pg r k _ Pl0 T J _ F ψ Zs N S0 S1 A
  exact passage_from_levels K F.base _ _ N S0 S1 A
end Formalism.L2.GlobalTheoryTheory.DivPassage
