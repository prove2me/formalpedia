-- Prove2me | Theorems.hex_01.hex_44.Thm_Nikodym_LowerBound_PrivateFamily_lineIdeal_injective
-- name    : Nikodym.LowerBound.PrivateFamily.lineIdeal_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:10:01.080582+00:00
-- url     : https://prove2.me/theorems/0144094b-6b06-5933-bc10-f8d8ddb8138d
-- title:
--   Private Family: line Ideal injective
-- statement:
--   Blueprint F05: the map `e ↦ λ_e` is injective.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L119-L122
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L119-L122

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
variable [Algebra F K]

theorem Nikodym.LowerBound.PrivateFamily.lineIdeal_injective : Function.Injective (P.lineIdeal (K := K)) := by sorry
