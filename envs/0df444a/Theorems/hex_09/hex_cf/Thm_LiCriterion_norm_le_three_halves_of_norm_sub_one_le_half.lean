-- Prove2me | Theorems.hex_09.hex_cf.Thm_LiCriterion_norm_le_three_halves_of_norm_sub_one_le_half
-- name    : LiCriterion.norm_le_three_halves_of_norm_sub_one_le_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:39:26.380861+00:00
-- url     : https://prove2.me/theorems/09cfb0a1-4b9a-4e28-8760-e40349502720
-- title:
--   Li Criterion: norm le three halves of norm sub one le half
-- statement:
--   If `‖w - 1‖ ≤ 1/2` then `‖w‖ ≤ 3/2`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOne.lean#L59-L70
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOne.lean#L59-L70

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
set_option autoImplicit false
open scoped BigOperators
open LiCriterion
noncomputable section

theorem LiCriterion.norm_le_three_halves_of_norm_sub_one_le_half {w : ℂ} (hw : ‖w - 1‖ ≤ (1 / 2 : ℝ)) :
    ‖w‖ ≤ (3 / 2 : ℝ) := by sorry
