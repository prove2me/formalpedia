-- Prove2me | solution 1 for UpperTheory.TNZ.step_indDetK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:52:41.380334+00:00
-- url     : https://prove2.me/submissions/ed5bbdbd-86b7-422e-b0ed-49aa05518f74

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_52.hex_ab.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PIndDetK
import Theorems.hex_97.hex_9a.Thm_UpperTheory_TNZ_P_indDetK_eq_of_eqOn_KO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
namespace UpperTheory.TNZ
theorem _root_.solution : InducedDeterminantTwist := by
  intro k _ _ _ _ s n d hd W _ _ ρ F F' h
  exact P_indDetK.eq_of_eqOn_KO d hd ρ F F' h
end UpperTheory.TNZ
