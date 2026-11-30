-- Prove2me | Theorems.hex_33.hex_e3.Thm_P2M_LiCriterion_XiGrowth_norm_completedRiemannZeta__le_0774a37c2291
-- name    : P2M_LiCriterion_XiGrowth_norm_completedRiemannZeta__le_0774a37c2291
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:17:48.331597+00:00
-- url     : https://prove2.me/theorems/33e3b761-2842-4c50-aaa7-f54c52cde01f
-- title:
--   P2 M Li Criterion Xi Growth norm completed Riemann Zeta  le 0774a37c2291: P2 M Li Criterion Xi Growth norm completed Riemann Zeta  le 0774a37c2291
-- statement:
--   The completed zeta `Λ₀`, bounded on the circle of radius `r`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L398-L413
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L398-L413

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem P2M_LiCriterion_XiGrowth_norm_completedRiemannZeta__le_0774a37c2291 {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x))) (z : ℂ) :
    ‖completedRiemannZeta₀ z‖ ≤ bnd C p ‖z‖ := by sorry

alias «LiCriterion».«XiGrowth».«norm_completedRiemannZeta₀_le» := P2M_LiCriterion_XiGrowth_norm_completedRiemannZeta__le_0774a37c2291
