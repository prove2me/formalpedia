-- Prove2me | Theorems.hex_27.hex_aa.Thm_Nikodym_LowerBound_PrivateFamily_card_restrict_le
-- name    : Nikodym.LowerBound.PrivateFamily.card_restrict_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:44:20.545895+00:00
-- url     : https://prove2.me/theorems/27aabca2-4423-48d7-a7e2-5dd7b205a186
-- title:
--   Private Family: card restrict le
-- statement:
--   Blueprint F05: a subfamily has at most as many lines as the family (the number of lines of
--   `P.restrict s` is `Fintype.card s = #s`, see `Fintype.card_coe`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L165-L167
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L165-L167

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.card_restrict_le (s : Finset E) : Fintype.card s ≤ Fintype.card E := by sorry
