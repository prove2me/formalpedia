-- Prove2me | Theorems.hex_28.hex_97.Thm_LiCriterion_norm_sq_eq_to_re_half
-- name    : LiCriterion.norm_sq_eq_to_re_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:06:57.571924+00:00
-- url     : https://prove2.me/theorems/28977cb3-4dbb-439f-8149-1e3bc6ec1083
-- title:
--   Li Criterion: norm sq eq to re half
-- statement:
--   The equality case: `‖ρ - 1‖² = ‖ρ‖² ↔ Re(ρ) = 1/2`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/MobiusMap.lean#L111-L135
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/MobiusMap.lean#L111-L135

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
set_option autoImplicit false
open LiCriterion
open Complex Real

theorem LiCriterion.norm_sq_eq_to_re_half (ρ : ℂ) : ‖ρ - 1‖ ^ 2 = ‖ρ‖ ^ 2 ↔ ρ.re = 1 / 2 := by sorry
