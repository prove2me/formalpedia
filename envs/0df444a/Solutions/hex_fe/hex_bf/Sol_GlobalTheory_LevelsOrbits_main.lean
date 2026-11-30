-- Prove2me | solution 1 for GlobalTheory.LevelsOrbits.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:44:23.38944+00:00
-- url     : https://prove2.me/submissions/5597129a-5684-4227-8580-f23189ede6a4

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CyclicSolvable
import Definitions.hex_ae.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSums
import Theorems.hex_37.hex_9f.Thm_GlobalTheory_LevelsOrbits_thlEq
import Theorems.hex_5b.hex_e3.Thm_GlobalTheory_LevelsOrbits_levelBound
import Theorems.hex_8c.hex_fa.Thm_GlobalTheory_LevelsOrbits_lemmaFe
import Theorems.hex_e0.hex_9f.Thm_GlobalTheory_LevelsOrbits_fInertReps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.L2.DIV Formalism.BasicNotions Formalism.UnitaryBoundIntegral
open GlobalTheory GlobalTheory.LevelsOrbits
namespace GlobalTheory.LevelsOrbits
theorem _root_.solution : ThlEq ∧ LevelBound ∧ LemmaFe ∧ FInertReps :=
  ⟨thlEq, levelBound, lemmaFe, fInertReps⟩
end GlobalTheory.LevelsOrbits
