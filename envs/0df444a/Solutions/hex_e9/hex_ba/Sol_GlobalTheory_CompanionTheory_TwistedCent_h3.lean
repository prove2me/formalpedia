-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwistedCent.h3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:42:02.701938+00:00
-- url     : https://prove2.me/submissions/dc9ea83a-40c4-4325-a14c-ef7fc8431714

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_77.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeThirdProperty
import Theorems.hex_78.hex_ad.Thm_GlobalTheory_CompanionTheory_TwistedCent_mem_twCent_twConj_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwistedCent
open PositivityTheory.Rg.Tf.Loc
namespace GlobalTheory.CompanionTheory.TwistedCent
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.H3 := fun _ _ θ g δ x => mem_twCent_twConj_iff θ g δ x
end GlobalTheory.CompanionTheory.TwistedCent
