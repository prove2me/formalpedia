-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuInjPfGlue.LeafKumMuInj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:59:34.614796+00:00
-- url     : https://prove2.me/submissions/d3201354-bca4-4742-9703-824298de604c

import Definitions.hex_5d.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
import Definitions.hex_17.hex_35.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosureProperties
import Definitions.hex_da.hex_a7.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPfGlue
import Theorems.hex_6e.hex_3c.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuInjPfGlue_cycPow
import Theorems.hex_54.hex_78.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuInjPfGlue_emptySec
import Theorems.hex_62.hex_19.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuInjPf_LeafKumMuInj_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuInjPfGlue
open LateralTheory.E.H2CurveOrder.LeafKumMuInjPf
namespace LateralTheory.E.H2CurveOrder.LeafKumMuInjPfGlue
theorem _root_.solution (hL : TwLocGen) (hG : GmSep) : LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf.LeafKumMuInj :=
  LateralTheory.E.H2CurveOrder.LeafKumMuInjPf.LeafKumMuInj_of hL hG cycPow emptySec
end LateralTheory.E.H2CurveOrder.LeafKumMuInjPfGlue
