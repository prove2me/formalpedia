-- Prove2me | Theorems.hex_3e.hex_2b.Thm_LiCriterion_one_lt_modulus_iff_re_lt_half
-- name    : LiCriterion.one_lt_modulus_iff_re_lt_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:58:39.022101+00:00
-- url     : https://prove2.me/theorems/3e2bbe66-8387-4330-923f-307784e9eb5b
-- title:
--   Li Criterion: one lt modulus iff re lt half
-- statement:
--   Exterior case: `1 < ‖1 - 1/ρ‖ ↔ Re(ρ) < 1/2` (for `ρ ≠ 0`).
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/MobiusMap.lean#L138-L181
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/MobiusMap.lean#L138-L181

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
set_option autoImplicit false
open LiCriterion
open Complex Real

theorem LiCriterion.one_lt_modulus_iff_re_lt_half (ρ : ℂ) (hρ : ρ ≠ 0) : 1 < ‖1 - 1 / ρ‖ ↔ ρ.re < 1 / 2 := by sorry
