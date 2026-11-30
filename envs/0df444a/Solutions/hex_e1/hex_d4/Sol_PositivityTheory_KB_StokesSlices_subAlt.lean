-- Prove2me | solution 1 for PositivityTheory.KB.StokesSlices.subAlt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:31:44.290281+00:00
-- url     : https://prove2.me/submissions/35a63fad-c8d5-401e-bff8-63e45ef44b00

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_67.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_AlternatingMapSubBaseEqAlternatingSumRemoveNth
import Theorems.hex_76.hex_0b.Thm_PositivityTheory_KB_StokesSlices_alternatingMap_sub_base_eq_alternating_sum_removeNth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
namespace PositivityTheory.KB.StokesSlices
theorem _root_.solution : StokesSimplexSubdivision := by
  intro V _ _ q f v
  exact alternatingMap_sub_base_eq_alternating_sum_removeNth q f.toAlternatingMap v
end PositivityTheory.KB.StokesSlices
