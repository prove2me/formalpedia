-- Prove2me | Theorems.hex_41.hex_3f.Thm_Sendov_padd_length
-- name    : Sendov.padd_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:02:51.372804+00:00
-- url     : https://prove2.me/theorems/413f417a-3838-4e52-9138-666bd2d39ecf
-- title:
--   Sendov: padd length
-- statement:
--   The Sendov construction uses the padd length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/PackBridge.lean#L260-L266
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/PackBridge.lean#L260-L266

import Definitions.hex_da.hex_c3.Def_Sendov_FiniteRange_Pack
import Definitions.hex_e9.hex_ce.Def_Sendov_FiniteRange_Recurrence
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
set_option autoImplicit false
open Sendov

theorem Sendov.padd_length (p q : List ℤ) : (padd p q).length = max p.length q.length := by sorry
