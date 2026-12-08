-- Prove2me | solution 1 for GlobalTheory.T.curveLattice_sigmaTwo_algebraic_of_invariants_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T17:08:49.994929+00:00
-- url     : https://prove2.me/submissions/acdf35fc-605b-4f03-8f43-0b195b6064d6

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CurveLatticeSigmaTwoAlgebraicOfInvariantsAlgebra
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsSigma
import Definitions.hex_0f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CurveLatticeSigmaTwoAlgebraicOfInvariantsAlgebraStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_82.hex_a4.Thm_GlobalTheory_CurveSigmaAlg_secondEisensteinAlgebraic_of_invAlg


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
theorem _root_.solution : Formalism.L2.KerInert.Sigma.InvAlg → Formalism.L2.KerInert.Sigma.SecondEisensteinAlgebraic := by
  first | exact @GlobalTheory.CurveSigmaAlg.secondEisensteinAlgebraic_of_invAlg | exact GlobalTheory.CurveSigmaAlg.secondEisensteinAlgebraic_of_invAlg | (intros; apply GlobalTheory.CurveSigmaAlg.secondEisensteinAlgebraic_of_invAlg <;> assumption)
end _root_.GlobalTheory.T
