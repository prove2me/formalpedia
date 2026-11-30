-- Prove2me | solution 1 for LateralTheory.E.ProjGPf.twist_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:30:23.32691+00:00
-- url     : https://prove2.me/submissions/a0992b5e-c682-4aa2-aa33-2db5d63e6b13

import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Definitions.hex_d2.hex_3a.Def_Development_EtaleCohomology_EtaleSheaves_ProjGPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf LateralTheory.E.TorEtPf
open LateralTheory LateralTheory.E LateralTheory.E.ProjGPf
variable {S : Type} [CommRing S]
namespace LateralTheory.E.ProjGPf
theorem _root_.solution {q : ℕ} [NeZero q] {A : Type} [CommRing A] {ε : ZMod q → A}
    (hε : CompleteOrthogonalIdempotents ε) (z : ZMod q → A) (k : ZMod q) :
    twist hε z k = ∑ c, ε c * z (k + c) := rfl
end LateralTheory.E.ProjGPf
