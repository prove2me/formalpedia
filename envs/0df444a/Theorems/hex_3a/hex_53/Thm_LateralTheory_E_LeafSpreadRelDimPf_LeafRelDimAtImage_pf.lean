-- Prove2me | Theorems.hex_3a.hex_53.Thm_LateralTheory_E_LeafSpreadRelDimPf_LeafRelDimAtImage_pf
-- name    : LateralTheory.E.LeafSpreadRelDimPf.LeafRelDimAtImage_pf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:08:58.805136+00:00
-- url     : https://prove2.me/theorems/3a530f80-f3c9-59de-81d4-da0143e58108
-- title:
--   Leaf Spread Rel Dim Pf: Leaf Rel Dim At Image pf
-- statement:
--   The Leaf Spread Rel Dim Pf construction uses the Leaf Rel Dim At Image pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadRelDimPf.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadRelDimPf.lean#L128-L133

import Definitions.hex_f2.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothPf
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_a9.hex_e4.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadRelDimPf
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
  LateralTheory.E.LeafPropsDescendPf LateralTheory.E.LeafPropsDescendPf.Split LateralTheory.E.LeafSpreadSmoothPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadRelDimPf

theorem LateralTheory.E.LeafSpreadRelDimPf.LeafRelDimAtImage_pf : LeafRelDimAtImage := by sorry
