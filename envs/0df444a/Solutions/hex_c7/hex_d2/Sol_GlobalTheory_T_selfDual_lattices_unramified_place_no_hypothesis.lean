-- Prove2me | solution 1 for GlobalTheory.T.selfDual_lattices_unramified_place_no_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:10:40.321007+00:00
-- url     : https://prove2.me/submissions/9107b451-57f3-4625-a9c3-6a8499b874bc

import Mathlib
import Definitions.hex_8a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticesUnramifiedPlaceNoHypothesis
import Definitions.hex_44.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeActions
import Definitions.hex_24.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticesUnramifiedPlaceNoHypothesisStatement
import Theorems.hex_bc.hex_49.Thm_GlobalTheory_UnramSelfDualClosed_selfDualLatticeLemmas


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
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeActions.SelfDualLatticeLemmas := by
  first | exact @GlobalTheory.UnramSelfDualClosed.selfDualLatticeLemmas | exact GlobalTheory.UnramSelfDualClosed.selfDualLatticeLemmas | (intros; apply GlobalTheory.UnramSelfDualClosed.selfDualLatticeLemmas <;> assumption)
end _root_.GlobalTheory.T
