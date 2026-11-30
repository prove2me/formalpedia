-- Prove2me | Theorems.hex_39.hex_67.Thm_LiCriterion_one_sub_one_div_one_sub_eq_inv_one_sub_one_div
-- name    : LiCriterion.one_sub_one_div_one_sub_eq_inv_one_sub_one_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:39:33.090904+00:00
-- url     : https://prove2.me/theorems/3967e198-211a-51bf-9961-a413166841f2
-- title:
--   Li Criterion: one sub one div one sub eq inv one sub one div
-- statement:
--   Algebraic identity used in zero pairing: if `z ≠ 0, 1`, then
--
--   `1 - 1/(1-z) = (1 - 1/z)⁻¹`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOne.lean#L87-L91
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOne.lean#L87-L91

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
set_option autoImplicit false
open scoped BigOperators
open LiCriterion
noncomputable section

theorem LiCriterion.one_sub_one_div_one_sub_eq_inv_one_sub_one_div {z : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1) :
    (1 : ℂ) - (1 : ℂ) / (1 - z) = ((1 : ℂ) - (1 : ℂ) / z)⁻¹ := by sorry
