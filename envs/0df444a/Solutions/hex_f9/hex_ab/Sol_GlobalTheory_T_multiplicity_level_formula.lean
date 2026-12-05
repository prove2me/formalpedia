-- Prove2me | solution 1 for GlobalTheory.T.multiplicity_level_formula
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:23:49.780615+00:00
-- url     : https://prove2.me/submissions/1627407e-8c94-4105-b371-6a2686f3fb88

import Mathlib
import Definitions.hex_f3.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityLevelFormula
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_f5.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityLevelFormulaStatement
import Theorems.hex_11.hex_ce.Thm_GlobalTheory_CompanionTheory_SiegLoc_NuIndex_nuLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : PositivityTheory.SiegelWeilFormula.Gunr.NuLev := by
  first | exact @GlobalTheory.CompanionTheory.SiegLoc.NuIndex.nuLev | exact GlobalTheory.CompanionTheory.SiegLoc.NuIndex.nuLev | (intros; apply GlobalTheory.CompanionTheory.SiegLoc.NuIndex.nuLev <;> assumption)
