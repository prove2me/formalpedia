-- Prove2me | Theorems.hex_37.hex_08.Thm_LateralTheory_E_LeafUnitAWPf_LeafUnitAW_of
-- name    : LateralTheory.E.LeafUnitAWPf.LeafUnitAW_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:41:54.044443+00:00
-- url     : https://prove2.me/theorems/3708dc79-9b00-53cb-bd27-7cb79884b602
-- title:
--   Leaf Unit AWPf: Leaf Unit AW of
-- statement:
--   The Leaf Unit AWPf construction uses the Leaf Unit AW of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitAWPf.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitAWPf.lean#L56-L58

import Definitions.hex_08.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRingUnitPf
import Definitions.hex_82.hex_d6.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitAWPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitAWPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafRingUnitPf

theorem LateralTheory.E.LeafUnitAWPf.LeafUnitAW_of : LeafUnitAW := by sorry
