-- Prove2me | Theorems.hex_0a.hex_2e.Thm_LiCriterion_XiGrowth_riemannXi_order_le_one
-- name    : LiCriterion.XiGrowth.riemannXi_order_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:21:05.069477+00:00
-- url     : https://prove2.me/theorems/0a2e6fd6-0632-46fc-886c-da9f1e959fa6
-- title:
--   Xi Growth: riemann Xi order le one
-- statement:
--   **The order of `ξ` is at most `1`.**
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L601-L626
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L601-L626

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem LiCriterion.XiGrowth.riemannXi_order_le_one : Hadamard.order riemannXi ≤ 1 := by sorry
