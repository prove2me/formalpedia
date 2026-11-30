-- Prove2me | Theorems.hex_29.hex_d3.Thm_LateralTheory_E_H2CurveOrder_TwLocGenPfSec_TwSecLoc_of
-- name    : LateralTheory.E.H2CurveOrder.TwLocGenPfSec.TwSecLoc_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:15.389818+00:00
-- url     : https://prove2.me/theorems/29d39e79-faf9-5ca1-9dbf-fe5d8aa808b0
-- title:
--   Tw Loc Gen Pf Sec: Tw Sec Loc of
-- statement:
--   The Tw Loc Gen Pf Sec construction uses the Tw Sec Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/TwLocGenPfSec.lean#L104-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/TwLocGenPfSec.lean#L104-L119

import Definitions.hex_5d.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
import Definitions.hex_69.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPfSec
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
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.TwLocGenPfSec

theorem LateralTheory.E.H2CurveOrder.TwLocGenPfSec.TwSecLoc_of (hZ : ZarPow) : LateralTheory.E.H2CurveOrder.TwLocGenPfSec.TwSecLoc := by sorry
