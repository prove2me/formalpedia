-- Prove2me | solution 1 for GlobalTheory.T.product_measure_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:34:07.715095+00:00
-- url     : https://prove2.me/submissions/5c33bd82-9c2e-4211-958d-e9c90380acb3

import Mathlib
import Definitions.hex_c6.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductMeasureStatement
import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_ac.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductMeasureStatementStatement
import Theorems.hex_d5.hex_62.Thm_GlobalTheory_CompanionTheory_ThTot_ProdMeasPf_prodMeas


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
theorem _root_.solution : ProdMeas := by
  first | exact @GlobalTheory.CompanionTheory.ThTot.ProdMeasPf.prodMeas | exact GlobalTheory.CompanionTheory.ThTot.ProdMeasPf.prodMeas | (intros; apply GlobalTheory.CompanionTheory.ThTot.ProdMeasPf.prodMeas <;> assumption)
end _root_.GlobalTheory.T
