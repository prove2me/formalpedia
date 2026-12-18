-- Prove2me | Theorems.hex_0d.hex_eb.Thm_HlawkaSchatten_SchattenSharpness_hlawka_12336_of_dual_moments
-- name    : HlawkaSchatten.SchattenSharpness.hlawka_12336_of_dual_moments
-- status  : Proved
-- author  : @DavidDenisov
-- created : 2026-12-18T01:39:07.016482+00:00
-- url     : https://prove2.me/theorems/0debe1da-829c-5d0d-a829-879cec6a3063
-- title:
--   Hlawka bound of 123.36 from two-dimensional moments in the dual alone
-- statement:
--   Let $E$ be a real normed space and let $q=256/255$. Assume that for every pair of continuous linear functionals $F,G$ on $E$ there is a positive measure $\mu$ on $\mathbb R^2$ with
--   $$
--    \|aF+bG\|^q=\int_{\mathbb R^2}|as+bt|^q\,d\mu(s,t)\qquad(a,b\in\mathbb R),
--   $$
--   with the displayed powers integrable. Then for any $X_1,X_2,X_3\in E$,
--   $$
--    \sum_i\|X_i\|-\Big\|\sum_iX_i\Big\|\le123.36\sum_{i<j}
--           (\|X_i\|+\|X_j\|-\|X_i+X_j\|).
--   $$
--   This improves the 123.91 estimate on the general matrix Hlawka problem at exponent 256 and dispenses with the primal isometry hypothesis. The dual hypothesis here applies to arbitrary pairs of functionals. Its derivation for Schatten duals by Heinävaara's theorem is given in the explanation outside the Lean proof.
-- source:
--   Matrix Hlawka mission https://prove2.me/missions/49b70bc2-47db-4a02-9c0e-09cb693faab8 • Real symmetric reduction https://prove2.me/theorems/f23e26b6-a96a-4703-a78f-9238713ef33a. New formulation by Codex, drawing on Ezzeri Esa’s Schatten and cyclic definitions and the Prove2Me diagonal campaign.

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

theorem HlawkaSchatten.SchattenSharpness.hlawka_12336_of_dual_moments (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (two : ∀ F G : E →L[ℝ] ℝ,
      ∃ μ : Measure (ℝ × ℝ), ∀ a b : ℝ,
       Integrable (fun t : ℝ × ℝ => |a*t.1 + b*t.2|^(256/255:ℝ)) μ ∧
       ‖a • F + b • G‖^(256/255:ℝ) = ∫ t : ℝ × ℝ, |a*t.1 + b*t.2|^(256/255:ℝ) ∂μ)
    (A B C : E) :
    ‖A‖+‖B‖+‖C‖-‖A+B+C‖ ≤
      123.36*((‖A‖+‖B‖-‖A+B‖)+(‖A‖+‖C‖-‖A+C‖)+(‖B‖+‖C‖-‖B+C‖)) := by sorry
