-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.etale_mu_twist_sections_surj_of_prim_root_pow_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:56:33.116123+00:00
-- url     : https://prove2.me/submissions/f855e7d6-0263-409f-9824-dbfa9a07360d

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Theorems.hex_d4.hex_4c.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_LeafKumMuSurjRoot_of
import Theorems.hex_ff.hex_34.Thm_P2M_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_LeafKumMuSurj_of__106be0c175d5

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
theorem _root_.solution (hP : LeafKumMuSurjPrim) (hW : LeafKumMuSurjPow) (hI : LeafKumMuSurjInj) : LeafKumMuSurj :=
  LeafKumMuSurj_of' (LeafKumMuSurjRoot_of hP hW) hI
end LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
