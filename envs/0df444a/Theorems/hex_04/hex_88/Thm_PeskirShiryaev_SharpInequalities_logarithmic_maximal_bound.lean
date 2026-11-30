-- Prove2me | Theorems.hex_04.hex_88.Thm_PeskirShiryaev_SharpInequalities_logarithmic_maximal_bound
-- name    : PeskirShiryaev.SharpInequalities.logarithmic_maximal_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:17.84288+00:00
-- url     : https://prove2.me/theorems/048863a7-1dd4-5a73-b1de-e29a5badc994
-- title:
--   Sharp logarithmic maximal inequality for nonnegative submartingales: the bound
-- statement:
--   Let $X=(X_t)_{t\ge0}$ be a nonnegative càdlàg uniformly integrable submartingale started at $x\ge0$, and fix $c>1$ and a cost $G(y)=y\log y$ or $G(y)=y\log^+y$. Then $X_t$ converges almost surely to a terminal variable $X_\infty$ as $t\to\infty$, and
--
--   $$\mathbb E\sup_{t>0}X_t\le W_G(x;c)+c\,\mathbb E\,G(X_\infty),$$
--
--   where $W_G(x;c)$ is given by (19.2.28) for $y\log y$ and by (19.2.45) for $y\log^+ y$. The expectations are extended: the left side may be $+\infty$ only if the right side is.
--
--   This is the inequality part of Corollary 19.6; the sharpness part is stated separately.
-- source:
--   Peskir and Shiryaev, Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), https://doi.org/10.1007/978-3-7643-7390-0, Section 19.2, printed pp. 274-282, Corollary 19.6, eq. (19.2.46)

import Definitions.hex_1f.hex_4c.Def_PeskirShiryaev_SharpInequalities_submartingaleSetting
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PeskirShiryaev.SharpInequalities

theorem logarithmic_maximal_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hX : IsUICadlagSubmartingale P ℱ X x) (k : LogCost) (c : ℝ) (hc : 1 < c) :
    ∃ Y : Ω → ℝ, AEMeasurable Y P ∧
      (∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (Y ω))) ∧
      fullMaximumExpectation P X ≤ (boundConstant k x c : EReal) +
        (c : EReal) * costExpectation P k Y := by sorry

end PeskirShiryaev.SharpInequalities
