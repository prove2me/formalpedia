-- Prove2me | Theorems.hex_32.hex_db.Thm_LateralTheory_E_LeafSpreadSmoothPf_LeafSpreadSmoothAff_of
-- name    : LateralTheory.E.LeafSpreadSmoothPf.LeafSpreadSmoothAff_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:07:03.817715+00:00
-- url     : https://prove2.me/theorems/32db065a-7410-5760-beca-3e8c5eafb5c3
-- title:
--   Leaf Spread Smooth Pf: Leaf Spread Smooth Aff of
-- statement:
--   The Leaf Spread Smooth Pf construction uses the Leaf Spread Smooth Aff of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSmoothPf.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSmoothPf.lean#L26-L35

import Definitions.hex_6b.hex_c1.Def_Development_EtaleCohomology_EtaleSheaves_PropertyDescent_LeafPropsDescendOf
import Definitions.hex_f2.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafPropsDescendPf LateralTheory.E.LeafPropsDescendPf.Split
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadSmoothPf

theorem LateralTheory.E.LeafSpreadSmoothPf.LeafSpreadSmoothAff_of (hA : LeafSpreadSmoothAffAt) : LeafSpreadSmoothAff := by sorry
