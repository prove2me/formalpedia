-- Prove2me | Theorems.hex_1a.hex_67.Thm_LiCriterion_XiGrowth_bnd_le_exp
-- name    : LiCriterion.XiGrowth.bnd_le_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:17:37.718244+00:00
-- url     : https://prove2.me/theorems/1a670db8-ca9e-5490-b35f-cd0d00840122
-- title:
--   Xi Growth: bnd le exp
-- statement:
--   The majorant, collapsed into a single exponential, for radii `≥ 1`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L425-L488
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L425-L488

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem LiCriterion.XiGrowth.bnd_le_exp {C p r : ℝ} (hC : 0 < C) (hp : 0 < p) (hr : 1 ≤ r) :
    bnd C p r ≤ (C * (1 + 2/p)) * rexp (4 * r * (Real.log r + cst p)) := by sorry
