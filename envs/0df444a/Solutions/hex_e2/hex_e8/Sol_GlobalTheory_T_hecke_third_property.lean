-- Prove2me | solution 1 for GlobalTheory.T.hecke_third_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:36:18.481785+00:00
-- url     : https://prove2.me/submissions/d9c15b21-d0f1-4055-8db8-02dfd5a6052a

import Mathlib
import Definitions.hex_77.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeThirdProperty
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_2d.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeThirdPropertyStatement
import Theorems.hex_e9.hex_ba.Thm_GlobalTheory_CompanionTheory_TwistedCent_h3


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
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.H3 := by
  first | exact @GlobalTheory.CompanionTheory.TwistedCent.h3 | exact GlobalTheory.CompanionTheory.TwistedCent.h3 | (intros; apply GlobalTheory.CompanionTheory.TwistedCent.h3 <;> assumption)
end _root_.GlobalTheory.T
