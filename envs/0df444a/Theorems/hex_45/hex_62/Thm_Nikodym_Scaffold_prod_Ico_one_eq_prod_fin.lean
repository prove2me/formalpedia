-- Prove2me | Theorems.hex_45.hex_62.Thm_Nikodym_Scaffold_prod_Ico_one_eq_prod_fin
-- name    : Nikodym.Scaffold.prod_Ico_one_eq_prod_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:12:20.345919+00:00
-- url     : https://prove2.me/theorems/45626629-3357-4366-aa40-feaef9f4242b
-- title:
--   Scaffold: prod Ico one eq prod fin
-- statement:
--   Reindex a product over `Ico 1 (k + 1)` as a product over `Fin k`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean#L105-L108
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean#L105-L108

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold

theorem Nikodym.Scaffold.prod_Ico_one_eq_prod_fin (f : ℕ → ℝ) (k : ℕ) :
    ∏ i ∈ Ico 1 (k + 1), f i = ∏ i : Fin k, f (i.val + 1) := by sorry
