-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.TwLocGenPfSec.TwSecLoc_of_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:04:41.821803+00:00
-- url     : https://prove2.me/submissions/b554f85d-499d-4620-b91a-84ef29ad978a

import Definitions.hex_5d.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
import Definitions.hex_69.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPfSec
import Theorems.hex_29.hex_d3.Thm_LateralTheory_E_H2CurveOrder_TwLocGenPfSec_TwSecLoc_of
import Theorems.hex_ea.hex_cc.Thm_LateralTheory_E_H2CurveOrder_TwLocGenPfSec_ZarPow_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.TwLocGenPfSec
namespace LateralTheory.E.H2CurveOrder.TwLocGenPfSec
theorem _root_.solution (hA : AlgPow) : LateralTheory.E.H2CurveOrder.TwLocGenPfSec.TwSecLoc := TwSecLoc_of (ZarPow_of hA)
end LateralTheory.E.H2CurveOrder.TwLocGenPfSec
