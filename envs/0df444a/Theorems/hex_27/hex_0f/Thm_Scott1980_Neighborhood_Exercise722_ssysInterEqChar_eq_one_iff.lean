-- Prove2me | Theorems.hex_27.hex_0f.Thm_Scott1980_Neighborhood_Exercise722_ssysInterEqChar_eq_one_iff
-- name    : Scott1980.Neighborhood.Exercise722.ssysInterEqChar_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:34.211426+00:00
-- url     : https://prove2.me/theorems/270f66b7-b7c0-5103-bfcc-bae78c6bf3c2
-- title:
--   Exercise722: ssys Inter Eq Char eq one iff
-- statement:
--   The Exercise722 construction uses the ssys Inter Eq Char eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Presentation.lean#L875-L897
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Presentation.lean#L875-L897

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_03.hex_fd.Def_Scott1980_Neighborhood_Exercise722Presentation
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open Set Domain.Recursive
set_option maxHeartbeats 5000000

theorem Scott1980.Neighborhood.Exercise722.ssysInterEqChar_eq_one_iff (n m k : ℕ) :
    ssysInterEqChar (Nat.pair n (Nat.pair m k)) = 1 ↔ SsysX n ∩ SsysX m = SsysX k := by sorry
