-- Prove2me | solution 1 for GlobalTheory.T.finite_euler_product_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:51:30.330322+00:00
-- url     : https://prove2.me/submissions/da22f227-66bb-45b8-9961-5a2177a135d5

import Mathlib
import Definitions.hex_5a.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteEulerProductOf
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_64.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteEulerProductOfStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_bc.hex_d2.Thm_P2M_GlobalTheory_CompanionTheory_EulerAsm_eulerFinOf__a7b0203c7041


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.BcB.G8.Fin.EulerFinOf' := by
  first | exact @GlobalTheory.CompanionTheory.EulerAsm.eulerFinOf' | exact GlobalTheory.CompanionTheory.EulerAsm.eulerFinOf' | (intros; apply GlobalTheory.CompanionTheory.EulerAsm.eulerFinOf' <;> assumption)
end _root_.GlobalTheory.T
