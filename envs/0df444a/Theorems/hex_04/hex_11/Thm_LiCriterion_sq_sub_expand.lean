-- Prove2me | Theorems.hex_04.hex_11.Thm_LiCriterion_sq_sub_expand
-- name    : LiCriterion.sq_sub_expand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:32:53.576992+00:00
-- url     : https://prove2.me/theorems/041112d8-571a-4ee8-9ffe-527a17cfc4a6
-- title:
--   Li Criterion: sq sub expand
-- statement:
--   Helper: expanding `(a - b)²`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/MobiusMap.lean#L38-L39
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/MobiusMap.lean#L38-L39

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
set_option autoImplicit false
open LiCriterion
open Complex Real

theorem LiCriterion.sq_sub_expand (a b : ℝ) : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by sorry
