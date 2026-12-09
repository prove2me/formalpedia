-- Prove2me | Theorems.hex_48.hex_b3.Thm_Helfgott_mellin_fd_one_book
-- name    : Helfgott.mellin_fd_one_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T13:26:31.89338+00:00
-- url     : https://prove2.me/theorems/48b39c9a-86fc-5141-918f-39e3948fdaea
-- statement:
--   M(1)=∫₀^∞ t²e^{−t²/2} e(δt) dt = η̂(−δ)：平滑 f_δ 在 s=1 处的 Mellin 变换等于高斯截断函数的 Fourier 变换在 −δ 处取值。

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real
open Helfgott

theorem Helfgott.mellin_fd_one_book (delta : ℝ) :
    mellin (fδ delta) 1 = FourierTransform.fourier (fun u : ℝ => ((if 0 < u then u ^ 2 * Real.exp (-u ^ 2 / 2) else 0 : ℝ) : ℂ)) (-delta) := by
  sorry
