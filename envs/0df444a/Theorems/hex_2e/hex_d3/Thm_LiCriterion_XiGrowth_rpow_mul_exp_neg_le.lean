-- Prove2me | Theorems.hex_2e.hex_d3.Thm_LiCriterion_XiGrowth_rpow_mul_exp_neg_le
-- name    : LiCriterion.XiGrowth.rpow_mul_exp_neg_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:53:39.52775+00:00
-- url     : https://prove2.me/theorems/2ed3d623-10ab-4df3-8d75-012da610228c
-- title:
--   Xi Growth: rpow mul exp neg le
-- statement:
--   The elementary bound `u ^ A * exp (-(p * u)) ≤ exp (A * log (A / p))`, valid for all
--   `u > 0`, `A ≥ 0`, `p > 0`.  This replaces any appeal to Stirling: it is just `log t ≤ t - 1`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L48-L70
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L48-L70

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem LiCriterion.XiGrowth.rpow_mul_exp_neg_le {u A p : ℝ} (hu : 0 < u) (hA : 0 ≤ A) (hp : 0 < p) :
    u ^ A * rexp (-(p * u)) ≤ rexp (A * Real.log (A / p)) := by sorry
