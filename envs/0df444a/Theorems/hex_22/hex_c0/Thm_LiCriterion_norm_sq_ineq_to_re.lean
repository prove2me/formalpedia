-- Prove2me | Theorems.hex_22.hex_c0.Thm_LiCriterion_norm_sq_ineq_to_re
-- name    : LiCriterion.norm_sq_ineq_to_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:07:07.586984+00:00
-- url     : https://prove2.me/theorems/22c00994-ba09-4953-b7f9-3224209bc6b7
-- title:
--   Li Criterion: norm sq ineq to re
-- statement:
--   Helper: norm-squared inequality implies `Re` inequality.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/MobiusMap.lean#L42-L79
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/MobiusMap.lean#L42-L79

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
set_option autoImplicit false
open LiCriterion
open Complex Real

theorem LiCriterion.norm_sq_ineq_to_re (ρ : ℂ) : ‖ρ - 1‖ ^ 2 < ‖ρ‖ ^ 2 ↔ ρ.re > 1 / 2 := by sorry
