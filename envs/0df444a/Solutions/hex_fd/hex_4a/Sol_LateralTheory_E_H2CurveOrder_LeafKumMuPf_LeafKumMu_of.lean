-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuPf.LeafKumMu_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:02:18.415824+00:00
-- url     : https://prove2.me/submissions/a2e4b4cd-f60e-47bc-9efa-6992b2f18699

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Definitions.hex_e0.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuPf
import Theorems.hex_0b.hex_e6.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuPf_LeafKumMuSec_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.H2CurveOrder.LeafKumMuPf
theorem _root_.solution (h8 : A8) (h10 : A10) (hU : LeafKumMuUnits) : LateralTheory.E.H2CurveOrder.LeafKumSeqPf.LeafKumMu := by
  intro _ q _ B _ hq
  obtain ⟨κ, hκ⟩ := LeafKumMuSec_of hU q B hq
  have b1 := h8 ℤ (ZMod q) (Int.castRingHom (ZMod q)) (sp B) (tw q 1) 1
  have b2 := h10 ℤ (sp B) κ hκ 1
  exact ⟨((AddEquiv.ofBijective _ b1).trans (AddEquiv.ofBijective _ b2)).symm⟩
end LateralTheory.E.H2CurveOrder.LeafKumMuPf
