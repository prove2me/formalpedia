-- Prove2me | Theorems.hex_39.hex_f7.Thm_Nikodym_LowerBound_PrivateFamily_restrict_b
-- name    : Nikodym.LowerBound.PrivateFamily.restrict_b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:27:34.182701+00:00
-- url     : https://prove2.me/theorems/39f79088-800e-5fca-b248-2ec0f71007c8
-- title:
--   Private Family: restrict b
-- statement:
--   Blueprint F05: anchors of the subfamily.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L155-L156
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L155-L156

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.restrict_b (s : Finset E) (e : s) : (P.restrict s).b e = P.b e := by sorry

attribute [defeq] Nikodym.LowerBound.PrivateFamily.restrict_b
