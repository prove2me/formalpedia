-- Prove2me | Theorems.hex_3d.hex_6f.Thm_LiCriterion_real_part_of_unit_circle_power
-- name    : LiCriterion.real_part_of_unit_circle_power
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:04:52.07348+00:00
-- url     : https://prove2.me/theorems/3d6f5866-9dee-459f-a2f6-ae5aebcbb194
-- title:
--   Li Criterion: real part of unit circle power
-- statement:
--   For w = e^(iθ) on the unit circle, we have:
--       Re(w^n) = cos(nθ)
--
--       This is Euler's formula: (e^(iθ))^n = e^(inθ) = cos(nθ) + i·sin(nθ).
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L1930-L1941
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L1930-L1941

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion

theorem LiCriterion.real_part_of_unit_circle_power (θ : ℝ) (n : ℕ) :
    (Complex.exp (θ * Complex.I) ^ n).re = Real.cos (n * θ) := by sorry
