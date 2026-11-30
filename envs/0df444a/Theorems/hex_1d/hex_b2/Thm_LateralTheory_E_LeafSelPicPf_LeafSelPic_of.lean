-- Prove2me | Theorems.hex_1d.hex_b2.Thm_LateralTheory_E_LeafSelPicPf_LeafSelPic_of
-- name    : LateralTheory.E.LeafSelPicPf.LeafSelPic_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:57.970217+00:00
-- url     : https://prove2.me/theorems/1db29334-830f-50f4-9c8c-a8e2de5b79f1
-- title:
--   Leaf Sel Pic Pf: Leaf Sel Pic of
-- statement:
--   The Leaf Sel Pic Pf construction uses the Leaf Sel Pic of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSelPicPf.lean#L35-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSelPicPf.lean#L35-L58

import Definitions.hex_b0.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LeafPicCut
import Definitions.hex_1b.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_LeafSelPicPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open nonZeroDivisors IsDedekindDomain
open LateralTheory LateralTheory.E LateralTheory.E.LeafSelPicPf
open LateralTheory.E.LeafPicCut

theorem LateralTheory.E.LeafSelPicPf.LeafSelPic_of : LeafSelPic := by sorry
