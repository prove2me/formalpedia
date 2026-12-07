-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.KLI.fP_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:26:53.908955+00:00
-- url     : https://prove2.me/submissions/b78a36b6-48cc-45d8-8ad3-611014b9d1fb

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d3.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzPolyMulGauss
import Definitions.hex_44.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_EqZeroOfEvalReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
theorem solution (a : ℂ) (P Q : PX m n) : fP (a • P + Q) = a • fP P + fP Q := by 
  funext u
  simp [fP, evX, add_mul, mul_assoc]
