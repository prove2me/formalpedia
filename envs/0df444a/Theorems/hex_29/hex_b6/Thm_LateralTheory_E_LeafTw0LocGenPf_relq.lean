-- Prove2me | Theorems.hex_29.hex_b6.Thm_LateralTheory_E_LeafTw0LocGenPf_relq
-- name    : LateralTheory.E.LeafTw0LocGenPf.relq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:02:21.541824+00:00
-- url     : https://prove2.me/theorems/29b6bc02-64bd-54ef-a6ce-99b439edae08
-- title:
--   Leaf Tw0 Loc Gen Pf: relq
-- statement:
--   The Leaf Tw0 Loc Gen Pf construction uses the relq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocGenOf.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocGenOf.lean#L31-L37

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

theorem LateralTheory.E.LeafTw0LocGenPf.relq {q : ℕ} {A : CommRingCat.{0}} (ζ ξ : Prim q A) (a : (ZMod q)ˣ) (h : ξ.1 = ζ.1 ^ (a : ZMod q).val) :
    (Submodule.Quotient.mk (Finsupp.single ξ 1) : (Prim q A →₀ ULift.{1} (ZMod q)) ⧸ twRel q 0 A) =
      Submodule.Quotient.mk (Finsupp.single ζ 1) := by sorry
