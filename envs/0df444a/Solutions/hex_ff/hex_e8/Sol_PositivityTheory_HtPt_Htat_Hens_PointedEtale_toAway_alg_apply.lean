-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.PointedEtale.toAway_alg_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:40:10.418039+00:00
-- url     : https://prove2.me/submissions/7cb92f7a-98ce-41f4-a2f0-23f0c3e57710

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [CommRing K] [Algebra R K]
open PositivityTheory.HtPt.Htat.Hens.PointedEtale
attribute [instance] _root_.PositivityTheory.HtPt.Htat.Hens.PointedEtale.commRing _root_.PositivityTheory.HtPt.Htat.Hens.PointedEtale.algebra _root_.PositivityTheory.HtPt.Htat.Hens.PointedEtale.etale
variable {R K}
namespace PositivityTheory.HtPt.Htat.Hens.PointedEtale
theorem _root_.solution (X : PointedEtale R K) (s : X) (hs : IsUnit (X.pt s)) (x : X) :
    (X.toAway s hs).alg x = algebraMap X (Localization.Away s) x := rfl
end PositivityTheory.HtPt.Htat.Hens.PointedEtale
