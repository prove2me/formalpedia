-- Prove2me | Theorems.hex_34.hex_ef.Thm_LateralTheory_E_LeafInclDescendPf_bcLift_isPullback
-- name    : LateralTheory.E.LeafInclDescendPf.bcLift_isPullback
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:11:06.971519+00:00
-- url     : https://prove2.me/theorems/34ef449a-c253-5108-bfe8-a8d8676d1cbc
-- title:
--   Leaf Incl Descend Pf: bc Lift is Pullback
-- statement:
--   The Leaf Incl Descend Pf construction uses the bc Lift is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafInclDescendPf.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafInclDescendPf.lean#L14-L21

import Definitions.hex_74.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjGluePf
import Definitions.hex_1a.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclDescendPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf
open LateralTheory LateralTheory.E LateralTheory.E.LeafInclDescendPf

theorem LateralTheory.E.LeafInclDescendPf.bcLift_isPullback {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R R'' : Subalgebra k Ω} (h : R ≤ R'')
    {Y D : Scheme.{0}} {g : Y ⟶ Sp Ω} {q : D ⟶ Sp R} {v : Y ⟶ D} (hp : IsPullback v g q (toR R)) :
    IsPullback (bcLift h hp.w) g (pullback.snd q (incl h)) (toR R'') := by sorry
