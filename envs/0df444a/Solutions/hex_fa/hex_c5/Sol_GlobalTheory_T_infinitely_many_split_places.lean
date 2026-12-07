-- Prove2me | solution 1 for GlobalTheory.T.infinitely_many_split_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:26:07.647763+00:00
-- url     : https://prove2.me/submissions/1f517a3b-7337-42e0-9563-2e764c36c64e

import Mathlib
import Definitions.hex_ab.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfinitelyManySplitPlaces
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_31.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfinitelyManySplitPlacesStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ae.hex_8d.Thm_GlobalTheory_FinPl_infinite_splitIdem_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair ValuativeRel NumberField Filter
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, {v : Pl D | ∃ (e : AE D) (ε : AF D.host.F), IsSplitIdem D e ∧ IsPlaceIdem D v ε ∧ e + cA D e = algebraMap (AF D.host.F) (AE D) ε}.Infinite := by
  first | exact @GlobalTheory.FinPl.infinite_splitIdem_places | exact GlobalTheory.FinPl.infinite_splitIdem_places | (intros; apply GlobalTheory.FinPl.infinite_splitIdem_places <;> assumption)
end _root_.GlobalTheory.T
