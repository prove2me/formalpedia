-- Prove2me | Theorems.hex_24.hex_b7.Thm_Nikodym_LowerBound_PrivateFamily_restrict_v
-- name    : Nikodym.LowerBound.PrivateFamily.restrict_v
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:30:42.012051+00:00
-- url     : https://prove2.me/theorems/24b70525-6149-40e8-a6ab-3fba51bee432
-- title:
--   Private Family: restrict v
-- statement:
--   Blueprint F05: directions of the subfamily.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L160-L161
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L160-L161

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.restrict_v (s : Finset E) (e : s) : (P.restrict s).v e = P.v e := by sorry

attribute [defeq] Nikodym.LowerBound.PrivateFamily.restrict_v
