-- Prove2me | solution 1 for P2M_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_LeafKumMuSurj_of__106be0c175d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:53:45.010526+00:00
-- url     : https://prove2.me/submissions/6825edaa-03df-48d4-91a0-522a909fb8d5

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Theorems.hex_37.hex_bf.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_LeafKumMuSurjUnit_pf
import Theorems.hex_99.hex_4a.Thm_P2M_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_LeafKumMuSurj_of___f01070da0bf8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
namespace LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
theorem _root_.solution (hR : LeafKumMuSurjRoot) (hI : LeafKumMuSurjInj) : LeafKumMuSurj :=
  LeafKumMuSurj_of'' LeafKumMuSurjUnit_pf hR hI
end LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
