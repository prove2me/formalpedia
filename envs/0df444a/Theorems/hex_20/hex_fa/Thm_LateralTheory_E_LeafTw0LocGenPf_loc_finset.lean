-- Prove2me | Theorems.hex_20.hex_fa.Thm_LateralTheory_E_LeafTw0LocGenPf_loc_finset
-- name    : LateralTheory.E.LeafTw0LocGenPf.loc_finset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:02:20.409305+00:00
-- url     : https://prove2.me/theorems/20faec3e-5466-5788-8959-b95ab94dcb68
-- title:
--   Leaf Tw0 Loc Gen Pf: loc finset
-- statement:
--   The Leaf Tw0 Loc Gen Pf construction uses the loc finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocGenOf.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocGenOf.lean#L12-L23

import Definitions.hex_e4.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_Geo
import Definitions.hex_49.hex_33.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocGenOf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocGenPf
open LateralTheory.E.LeafTw0LocGenPfA LateralTheory.E.LeafTw0LocGenPfB

theorem LateralTheory.E.LeafTw0LocGenPf.loc_finset {ι : Type*} [DecidableEq ι] {U : Scheme.{0}} (s : Finset ι)
    {P : ι → ∀ V : Scheme.{0}, (V ⟶ U) → Prop}
    (h : ∀ i ∈ s, Loc U (P i)) : Loc U fun V g => ∀ i ∈ s, P i V g := by sorry
