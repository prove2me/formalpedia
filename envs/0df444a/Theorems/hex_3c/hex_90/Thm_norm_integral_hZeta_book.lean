-- Prove2me | Theorems.hex_3c.hex_90.Thm_norm_integral_hZeta_book
-- name    : norm_integral_hZeta_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T15:08:45.586114+00:00
-- url     : https://prove2.me/theorems/3c90d137-45a2-5672-92b8-4ba3f13c9f1c
-- statement:
--   竖线 s = -1/2 + iy 上 hZeta 的积分：∫ hZeta (fδ δ) x (-1/2+iy) dy 的模不超过 x^(-1/2) * V_ζ(δ)，其中 V_ζ 为 Bz 对数导数界与 Gr 指数衰减界给出的常数。

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Definitions.hex_b9.hex_b1.Def_Helfgott_ZetaConsts

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Topology
open Helfgott

theorem norm_integral_hZeta_book :
    ∀ (delta : ℝ) {x : ℝ}, 0 < x →
      ‖∫ y : ℝ, hZeta (fδ delta) x (((- 1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
        x ^ (-(1 / 2) : ℝ) * Vzc delta := by
  sorry
