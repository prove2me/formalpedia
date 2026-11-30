-- Prove2me | Theorems.hex_37.hex_0a.Thm_LateralTheory_E_H2CurveOrder_LeafKumSecSurjPf_LeafKumSecSurj_of
-- name    : LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf.LeafKumSecSurj_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:41:09.826525+00:00
-- url     : https://prove2.me/theorems/370a68ec-278f-599f-bb17-e3f9f9df8e22
-- title:
--   Leaf Kum Sec Surj Pf: Leaf Kum Sec Surj of
-- statement:
--   The Leaf Kum Sec Surj Pf construction uses the Leaf Kum Sec Surj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumSecSurjPf.lean#L50-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumSecSurjPf.lean#L50-L63

import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
import Definitions.hex_97.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf

theorem LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf.LeafKumSecSurj_of (hR : LeafUnitRoot) : LateralTheory.E.H2CurveOrder.KummerH0Surjection.LeafKumSecSurj := by sorry
