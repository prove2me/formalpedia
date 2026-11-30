-- Prove2me | solution 1 for GlobalTheory.T.lattice_second_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:42:43.393212+00:00
-- url     : https://prove2.me/submissions/ce1d7c47-fe84-4dc3-85e2-c700a38da202

import Mathlib
import Definitions.hex_54.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSecondProperty
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_ef.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSecondPropertyStatement
import Theorems.hex_a1.hex_8d.Thm_GlobalTheory_CompanionTheory_Tf_Loc_stableLattice_unitIntegral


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
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.D0a → PositivityTheory.Rg.Tf.Loc.L2 := by
  first | exact @GlobalTheory.CompanionTheory.Tf.Loc.stableLattice_unitIntegral | exact GlobalTheory.CompanionTheory.Tf.Loc.stableLattice_unitIntegral | (intros; apply GlobalTheory.CompanionTheory.Tf.Loc.stableLattice_unitIntegral <;> assumption)
end _root_.GlobalTheory.T
