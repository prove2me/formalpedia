-- Prove2me | Theorems.hex_1c.hex_d0.Thm_LateralTheory_E_LeafHalf1Pf_JM
-- name    : LateralTheory.E.LeafHalf1Pf.JM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:56:03.52344+00:00
-- url     : https://prove2.me/theorems/1cd027fb-d279-57d0-870b-92296c2864d0
-- title:
--   Leaf Half1 Pf: JM
-- statement:
--   The Leaf Half1 Pf construction uses the JM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L224-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L224-L229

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

theorem LateralTheory.E.LeafHalf1Pf.JM {T : Spc} {a b : ℕ} (s t : T ⟶ ofCat (cat1 a b)) (h1 : s ≫ ofCatMap (sig a b) = t ≫ ofCatMap (sig a b))
    (h2 : s ≫ ofCatMap (pr1 a b) = t ≫ ofCatMap (pr1 a b)) : s = t := by sorry
