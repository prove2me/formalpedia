-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage.trivAmb_partLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:02:19.475562+00:00
-- url     : https://prove2.me/submissions/00f746c4-e68e-471b-9aae-ba77d2d906ad

import Definitions.hex_71.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassage
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
import Definitions.hex_0c.hex_80.Def_Lemmata_GeneralBFactThirdAlt_Imports
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace Formalism.L2.GlobalTheoryTheory.DivPassage
theorem _root_.solution (S : IndefData Df) : (trivAmb S).partLat (trivAmb S).ep0 = S.RR := by
  apply le_antisymm inf_le_left
  intro y hy
  refine ⟨hy, y, ?_⟩
  show (1 : Matrix (Fin S.D) (Fin S.D) K) *ᵥ y = y
  exact Matrix.one_mulVec y
end Formalism.L2.GlobalTheoryTheory.DivPassage
