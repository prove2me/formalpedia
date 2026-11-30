-- Prove2me | Theorems.hex_41.hex_3b.Thm_Stable_hist_finite
-- name    : Stable.hist_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T20:44:11.1457+00:00
-- url     : https://prove2.me/theorems/413ba384-1b16-4b85-86d3-00d9a2a0d337
-- title:
--   Stable: hist finite
-- statement:
--   Histories in a general event structure are finite.
--
--   Source: https://github.com/vikraman/event-structures/blob/cbc44b31dd3613d03da2735597d48fb9d4872fdf/EventStructures/Stable/Prime.lean#L46-L89
-- source:
--   https://github.com/vikraman/event-structures/blob/cbc44b31dd3613d03da2735597d48fb9d4872fdf/EventStructures/Stable/Prime.lean#L46-L89

import Definitions.hex_df.hex_b6.Def_EventStructures_Stable_Basic
import Definitions.hex_c2.hex_fa.Def_EventStructures_Stable_Prime
set_option autoImplicit true
open ConfFamily
variable {L : Type*} {F : ConfFamily L}
open Stable

theorem Stable.hist_finite (G : GES L) (hF : Stable G.toFamily) {c : Set G.Event}
    (hc : G.isConf c) {x : G.Event} (hx : x ∈ c) :
    (hist G.toFamily c x).Finite := by sorry
