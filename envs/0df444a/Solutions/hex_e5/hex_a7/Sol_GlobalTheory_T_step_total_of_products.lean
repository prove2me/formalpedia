-- Prove2me | solution 1 for GlobalTheory.T.step_total_of_products
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:48:08.982094+00:00
-- url     : https://prove2.me/submissions/f8a62e8d-c91e-4eb3-a0f3-3bfc3272de23

import Mathlib
import Definitions.hex_e2.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StepTotalOfProducts
import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_e9.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StepTotalOfProductsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_86.hex_6d.Thm_GlobalTheory_CompanionTheory_ThTot_stepTotal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.ThTot
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ProdTh → ProdMeas → StepTotal := by
  first | exact @GlobalTheory.CompanionTheory.ThTot.stepTotal | exact GlobalTheory.CompanionTheory.ThTot.stepTotal | (intros; apply GlobalTheory.CompanionTheory.ThTot.stepTotal <;> assumption)
end _root_.GlobalTheory.T
