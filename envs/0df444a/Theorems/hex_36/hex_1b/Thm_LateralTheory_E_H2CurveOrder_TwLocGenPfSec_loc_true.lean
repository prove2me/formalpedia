-- Prove2me | Theorems.hex_36.hex_1b.Thm_LateralTheory_E_H2CurveOrder_TwLocGenPfSec_loc_true
-- name    : LateralTheory.E.H2CurveOrder.TwLocGenPfSec.loc_true
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:56:13.874623+00:00
-- url     : https://prove2.me/theorems/361bf173-0b2a-57d5-acf7-17a0918045e0
-- title:
--   Tw Loc Gen Pf Sec: loc true
-- statement:
--   The Tw Loc Gen Pf Sec construction uses the loc true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/TwLocGenPfSec.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/TwLocGenPfSec.lean#L24-L25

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

theorem LateralTheory.E.H2CurveOrder.TwLocGenPfSec.loc_true (U : Scheme.{0}) : Loc U fun _ _ => True := by sorry
