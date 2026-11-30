-- Prove2me | Theorems.hex_2b.hex_f5.Thm_LateralTheory_E_LeafSpreadSeparatedPf_incl_comp
-- name    : LateralTheory.E.LeafSpreadSeparatedPf.incl_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:09:36.143831+00:00
-- url     : https://prove2.me/theorems/2bf58988-5307-5172-a00a-aec5e2d1382d
-- title:
--   Leaf Spread Separated Pf: incl comp
-- statement:
--   The Leaf Spread Separated Pf construction uses the incl comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSeparatedPf.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSeparatedPf.lean#L9-L11

import Definitions.hex_c8.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadProperPf
import Definitions.hex_3c.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSeparatedPf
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
  LateralTheory.E.LeafPropsDescendPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadSeparatedPf

theorem LateralTheory.E.LeafSpreadSeparatedPf.incl_comp {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R S R' : Subalgebra k Ω} (h : R ≤ S)
    (h' : S ≤ R') : incl h' ≫ incl h = incl (h.trans h') := by sorry
