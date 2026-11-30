-- Prove2me | Theorems.hex_45.hex_dd.Thm_LateralTheory_E_H2CurveOrder_LeafKumSeqPf_LeafKumSeq_of
-- name    : LateralTheory.E.H2CurveOrder.LeafKumSeqPf.LeafKumSeq_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:30:43.961996+00:00
-- url     : https://prove2.me/theorems/45dd026a-a5fe-524f-8317-9472417b1385
-- title:
--   Leaf Kum Seq Pf: Leaf Kum Seq of
-- statement:
--   The Leaf Kum Seq Pf construction uses the Leaf Kum Seq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumSeqPf.lean#L34-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumSeqPf.lean#L34-L79

import Definitions.hex_ee.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumCut
import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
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
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumSeqPf

theorem LateralTheory.E.H2CurveOrder.LeafKumSeqPf.LeafKumSeq_of (hM : LeafKumMu) (hH : KummerUnitsSurjectH0) : LateralTheory.E.LeafKumCut.LeafKumSeq := by sorry
