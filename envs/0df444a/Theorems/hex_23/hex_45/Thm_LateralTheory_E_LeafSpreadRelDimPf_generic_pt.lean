-- Prove2me | Theorems.hex_23.hex_45.Thm_LateralTheory_E_LeafSpreadRelDimPf_generic_pt
-- name    : LateralTheory.E.LeafSpreadRelDimPf.generic_pt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:08:56.268165+00:00
-- url     : https://prove2.me/theorems/2345e1d3-d403-5935-9e21-8593ccb4f0cb
-- title:
--   Leaf Spread Rel Dim Pf: generic pt
-- statement:
--   The Leaf Spread Rel Dim Pf construction uses the generic pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadRelDimPf.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadRelDimPf.lean#L21-L26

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

theorem LateralTheory.E.LeafSpreadRelDimPf.generic_pt {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (R : Subalgebra k Ω) (ω : Sp Ω) :
    (show PrimeSpectrum R from toR R ω).asIdeal = ⊥ := by sorry
