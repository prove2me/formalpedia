-- Prove2me | Theorems.hex_48.hex_9d.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuMapPf_LeafKumMuMap_of
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuMapPf.LeafKumMuMap_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:31:42.578646+00:00
-- url     : https://prove2.me/theorems/489d3157-21a3-56d0-a954-8df34c0a6487
-- title:
--   Leaf Kum Mu Map Pf: Leaf Kum Mu Map of
-- statement:
--   The Leaf Kum Mu Map Pf construction uses the Leaf Kum Mu Map of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuMapPf.lean#L196-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuMapPf.lean#L196-L198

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

theorem LateralTheory.E.H2CurveOrder.LeafKumMuMapPf.LeafKumMuMap_of : LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf.LeafKumMuMap := by sorry
