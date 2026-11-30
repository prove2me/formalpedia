-- Prove2me | solution 1 for PositivityTheory.HtPt.Twpdiv.Ord.evHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:48:22.81017+00:00
-- url     : https://prove2.me/submissions/88c6d258-4f72-4004-93d4-a9c579bc899e

import Mathlib
import Definitions.hex_5e.hex_1f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PairingExtends
import Definitions.hex_0a.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivHopf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.PDiv Coalgebra Bialgebra WithConv
variable {R : Type} [CommRing R] {T : Type} [CommGroup T] {A : Subalgebra R (T → R)}
open PositivityTheory.HtPt.Twpdiv.Ord
variable (h : IsHopfOrder A)
variable [Finite T]
namespace PositivityTheory.HtPt.Twpdiv.Ord
theorem _root_.solution (t : T) : evHom h t = toConv (ev h t) := rfl
end PositivityTheory.HtPt.Twpdiv.Ord
