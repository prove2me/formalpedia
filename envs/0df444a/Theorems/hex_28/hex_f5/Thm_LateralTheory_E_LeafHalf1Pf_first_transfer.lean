-- Prove2me | Theorems.hex_28.hex_f5.Thm_LateralTheory_E_LeafHalf1Pf_first_transfer
-- name    : LateralTheory.E.LeafHalf1Pf.first_transfer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:56:06.773372+00:00
-- url     : https://prove2.me/theorems/28f58ed7-7dc7-524d-9013-2c3598ec37ed
-- title:
--   Leaf Half1 Pf: first transfer
-- statement:
--   The Leaf Half1 Pf construction uses the first transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L190-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L190-L196

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf

theorem LateralTheory.E.LeafHalf1Pf.first_transfer {a : ℕ} {A : Type} [CommRing A] (g : GL (Fin a) A) (u : Aˣ) (v0 vi : Fin a → A)
    (h : Matrix.mulVec (g : Matrix (Fin a) (Fin a) A) v0 = (u : A) • vi) (h0 : Ideal.span (Set.range v0) = ⊤) : Ideal.span (Set.range vi) = ⊤ := by sorry
