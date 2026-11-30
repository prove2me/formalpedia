-- Prove2me | Theorems.hex_3a.hex_69.Thm_LateralTheory_E_SheafPushoutSquare_LeafSheafPush_pf
-- name    : LateralTheory.E.SheafPushoutSquare.LeafSheafPush_pf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:55:13.475314+00:00
-- url     : https://prove2.me/theorems/3a699db5-a60a-50ac-b62e-67afc7bdaea7
-- title:
--   Sheaf Pushout Square: Leaf Sheaf Push pf
-- statement:
--   The Sheaf Pushout Square construction uses the Leaf Sheaf Push pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SheafPushoutSquare.lean#L26-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SheafPushoutSquare.lean#L26-L81

import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
import Definitions.hex_5d.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_SheafPushoutSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcPf LateralTheory.E.LeafSqPf
open LateralTheory LateralTheory.E LateralTheory.E.SheafPushoutSquare

theorem LateralTheory.E.SheafPushoutSquare.LeafSheafPush_pf : LeafSheafPush := by sorry
