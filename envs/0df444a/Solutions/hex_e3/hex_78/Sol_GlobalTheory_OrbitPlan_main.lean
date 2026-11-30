-- Prove2me | solution 1 for GlobalTheory.OrbitPlan.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:27:30.440691+00:00
-- url     : https://prove2.me/submissions/bb9e369c-3b53-4128-b3bf-a94e0d5cd8ca

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_00.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DropLevelsBasic
import Definitions.hex_02.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MulFlowValLe
import Definitions.hex_ab.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ParametersSmallBoundStatement
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_c4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OrbitSumFiftyOne
import Theorems.hex_c9.hex_f7.Thm_GlobalTheory_OrbitPlan_orbit_sum_fifty_one
import Theorems.hex_b5.hex_21.Thm_GlobalTheory_OrbitPlan_contentOrbit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.OrbitPlan
namespace GlobalTheory.OrbitPlan
theorem _root_.solution : WindowedChoiceExistsWithBound ∧ ContentOrbit := ⟨orbit_sum_fifty_one, contentOrbit⟩
end GlobalTheory.OrbitPlan
