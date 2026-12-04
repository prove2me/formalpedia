-- Prove2me | solution 1 for Formalism.MainNotions.RT.lemma_B_second_branch_of_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:47:46.552053+00:00
-- url     : https://prove2.me/submissions/a42d6958-2537-495b-92e9-36f9260b3a3e

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_4c.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_LemmaBSecondBranchOfLength
import Theorems.hex_ac.hex_3d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_second_branch_incl_length_of_second


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Classical
namespace Formalism.MainNotions.RT
theorem _root_.solution (D : D7) (u : D.what₂.Word) (hT : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.FormsCompatible D u ∧ product_first_zeroth_parts.admS D u)
    (h : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.SeenPlaceLatticeLengthFormula D u) : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.SecondBranchInclusionLength D u := by
  obtain ⟨T, -⟩ := hT.1
  exact Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.second_branch_incl_length_of_second T h
end Formalism.MainNotions.RT
