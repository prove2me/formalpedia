-- Prove2me | Theorems.hex_30.hex_fa.Thm_LateralTheory_E_LeafPairRelPf_incl_incl
-- name    : LateralTheory.E.LeafPairRelPf.incl_incl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:04:19.652075+00:00
-- url     : https://prove2.me/theorems/30faa672-de58-5ae4-8077-1764ca67364e
-- title:
--   Leaf Pair Rel Pf: incl incl
-- statement:
--   The Leaf Pair Rel Pf construction uses the incl incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPairRelPf.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPairRelPf.lean#L9-L12

import Definitions.hex_6a.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafTripleFPPf
import Definitions.hex_f2.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LeafPairRelPf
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
  LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafTripleFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafPairRelPf

theorem LateralTheory.E.LeafPairRelPf.incl_incl {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R R' R'' : Subalgebra k Ω} (h : R ≤ R')
    (h' : R' ≤ R'') : incl h' ≫ incl h = incl (h.trans h') := by sorry
