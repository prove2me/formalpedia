-- Prove2me | Theorems.hex_10.hex_2a.Thm_LateralTheory_E_LeafMapFPPf2_dgMap_isPullback
-- name    : LateralTheory.E.LeafMapFPPf2.dgMap_isPullback
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:11:35.348132+00:00
-- url     : https://prove2.me/theorems/102ac17c-ae95-5b2d-9fd3-191cedefc5a8
-- title:
--   Leaf Map FPPf2: dg Map is Pullback
-- statement:
--   The Leaf Map FPPf2 construction uses the dg Map is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DgMapIsPullback.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DgMapIsPullback.lean#L9-L14

import Definitions.hex_1e.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_LeafMapFPPf
import Definitions.hex_d8.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_DgMapIsPullback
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
  LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafPairFPPf LateralTheory.E.LeafMapFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafMapFPPf2

theorem LateralTheory.E.LeafMapFPPf2.dgMap_isPullback {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R : Subalgebra k Ω} {D1 : Scheme.{0}}
    (q1 : D1 ⟶ Sp R) {S T : Subalgebra k Ω} (hS : R ≤ S) (hT : R ≤ T) (h : S ≤ T) :
    IsPullback (dgMap q1 hS hT h) (pullback.snd q1 (incl hT)) (pullback.snd q1 (incl hS)) (incl h) := by sorry
