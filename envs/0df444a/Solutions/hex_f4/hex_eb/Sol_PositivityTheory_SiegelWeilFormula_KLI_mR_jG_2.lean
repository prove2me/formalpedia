-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.KLI.mR_jG
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:37:56.326261+00:00
-- url     : https://prove2.me/submissions/380956d0-cdc3-4d54-8637-219e9c73bcde

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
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
theorem solution : mR (jG n) = JJ n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
