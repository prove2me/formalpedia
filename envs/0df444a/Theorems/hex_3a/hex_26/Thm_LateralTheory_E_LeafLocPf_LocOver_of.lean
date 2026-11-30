-- Prove2me | Theorems.hex_3a.hex_26.Thm_LateralTheory_E_LeafLocPf_LocOver_of
-- name    : LateralTheory.E.LeafLocPf.LocOver_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:59.481257+00:00
-- url     : https://prove2.me/theorems/3a267e35-f4b9-57e3-9b32-3dc910ab176a
-- title:
--   Leaf Loc Pf: Loc Over of
-- statement:
--   The Leaf Loc Pf construction uses the Loc Over of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLocPf.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLocPf.lean#L35-L40

import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
import Definitions.hex_5b.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafLocPf

theorem LateralTheory.E.LeafLocPf.LocOver_of (hS : LocSec) (hL : LocSlice) : LocOver := by sorry
