-- Prove2me | Theorems.hex_41.hex_fb.Thm_Helfgott_integral_norm_sq_PhiG_book
-- name    : Helfgott.integral_norm_sq_PhiG_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T10:28:08.886581+00:00
-- url     : https://prove2.me/theorems/41fb0254-01b4-52b7-8daf-9d278d17ce19
-- title:
--   Plancherel mass of the vertical Mellin transform
-- statement:
--   For $\varphi:\mathbb R\to\mathbb C$ and $\Phi(u)=e^{-u/2}\varphi(e^{-u})$, one has $\int_{\mathbb R}\|\Phi(u)\|^2\,du=\int_0^{\infty}\|\varphi(v)\|^2\,dv$. That is, the Plancherel mass of the vertical Mellin transform $t\mapsto\mathcal M\varphi(1/2+it)$ equals the $L^2$ mass of $\varphi$ on the positive half-line.
-- source:
--   TernaryGoldbach.Explicit.MellinPlancherelGen.integral_norm_sq_PhiG

import Mathlib
import Definitions.hex_79.hex_84.Def_Helfgott_PhiG
import Theorems.hex_6b.hex_ae.Thm_Helfgott_integral_exp_neg_comp_book
open Complex MeasureTheory Set Filter
open scoped Real

namespace Helfgott

theorem integral_norm_sq_PhiG_book (φ : ℝ → ℂ) :
    ∫ u : ℝ, ‖PhiG φ u‖ ^ 2 = ∫ v in Set.Ioi (0 : ℝ), ‖φ v‖ ^ 2 := by sorry

end Helfgott
