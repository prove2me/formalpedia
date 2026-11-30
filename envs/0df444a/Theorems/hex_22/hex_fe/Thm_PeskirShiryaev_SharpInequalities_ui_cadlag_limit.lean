-- Prove2me | Theorems.hex_22.hex_fe.Thm_PeskirShiryaev_SharpInequalities_ui_cadlag_limit
-- name    : PeskirShiryaev.SharpInequalities.ui_cadlag_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:20.940442+00:00
-- url     : https://prove2.me/theorems/22feac0b-235c-4a1b-ab31-1abe5e9d7aa9
-- title:
--   Terminal limit and closure of a uniformly integrable càdlàg submartingale
-- statement:
--   Let $X=(X_t)_{t\ge0}$ be a nonnegative càdlàg uniformly integrable submartingale started at $x$ (in the sense of the definition layer: right-continuous paths with finite left limits, outside one null set). Then there is a measurable integrable random variable $X_\infty$ such that
--
--   1. $X_t\to X_\infty$ almost surely as $t\to\infty$;
--   2. for every $t\ge0$, $$X_t\le\mathbb E[X_\infty\mid\mathcal F_t]\quad\text{almost surely.}$$
--
--   This is the existence of the terminal variable $X_\infty$ invoked in Corollary 19.6 (reference (B1) on printed page 61), together with the closure of the submartingale by its terminal value.
-- source:
--   Peskir and Shiryaev, Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), https://doi.org/10.1007/978-3-7643-7390-0, Section 19.2, printed pp. 274-282, Corollary 19.6 (p. 282) and fact (B1), p. 61

import Definitions.hex_1f.hex_4c.Def_PeskirShiryaev_SharpInequalities_submartingaleSetting
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PeskirShiryaev.SharpInequalities

theorem ui_cadlag_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (hX : IsUICadlagSubmartingale P ℱ X x) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ Integrable Y P ∧
      (∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (Y ω))) ∧
      ∀ t, X t ≤ᵐ[P] P[Y | ℱ t] := by sorry

end PeskirShiryaev.SharpInequalities
