-- Prove2me | solution 1 for GlobalTheory.T.siegel_weil_rank_one_base_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:08:47.63326+00:00
-- url     : https://prove2.me/submissions/9228d40a-0b5d-429b-bf30-1d420ebf4651

import Mathlib
import Definitions.hex_d3.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilRankOneBaseCase
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_91.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilRankOneBaseCaseStatement
import Theorems.hex_65.hex_9e.Thm_GlobalTheory_CompanionTheory_Base1_baseOne_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Base1
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Prop1 → Simil → Hasse → Cnt → PositivityTheory.SiegelWeilFormula.Densx.BaseOne := by
  first | exact @GlobalTheory.CompanionTheory.Base1.baseOne_of_parts | exact GlobalTheory.CompanionTheory.Base1.baseOne_of_parts | (intros; apply GlobalTheory.CompanionTheory.Base1.baseOne_of_parts <;> assumption)
end _root_.GlobalTheory.T
