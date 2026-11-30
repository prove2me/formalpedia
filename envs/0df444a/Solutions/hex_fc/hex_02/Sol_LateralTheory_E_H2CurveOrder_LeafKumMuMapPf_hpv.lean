-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuMapPf.hpv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:32:51.818794+00:00
-- url     : https://prove2.me/submissions/31501e9f-b05b-4182-9985-f64b41f7291e

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_dc.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuMapPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuMapPf
variable (q : ℕ) [NeZero q]
omit [NeZero q]
namespace LateralTheory.E.H2CurveOrder.LeafKumMuMapPf
theorem _root_.solution : tG ≫ (LateralTheory.E.H2CurveOrder.LeafKumSeqPf.powGm q).hom = Functor.whiskerLeft Scheme.Γ (LateralTheory.E.H2CurveOrder.LeafKumSeqPf.powNat q) ≫ tG :=
  (toSheafify_naturality _ _).symm
end LateralTheory.E.H2CurveOrder.LeafKumMuMapPf
