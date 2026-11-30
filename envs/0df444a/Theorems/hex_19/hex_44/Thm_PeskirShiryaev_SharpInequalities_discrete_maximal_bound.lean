-- Prove2me | Theorems.hex_19.hex_44.Thm_PeskirShiryaev_SharpInequalities_discrete_maximal_bound
-- name    : PeskirShiryaev.SharpInequalities.discrete_maximal_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:20.969752+00:00
-- url     : https://prove2.me/theorems/1944e138-11db-4b73-ae2c-2da9209c73c3
-- title:
--   Discrete-time sharp logarithmic maximal inequality
-- statement:
--   Let $(Y_n)_{n\ge0}$ be a submartingale with respect to a filtration $(\mathcal G_n)$ on a probability space, with $Y_n\ge0$ almost surely and $Y_0=x\ge0$ almost surely. Fix $c>1$ and a cost $G(y)=y\log y$ or $G(y)=y\log^+y$, with constant $W_G(x;c)$ from (19.2.28) or (19.2.45). Then for every $n$,
--
--   $$\mathbb E\max_{0\le j\le n}Y_j\le W_G(x;c)+c\,\mathbb E\,G(Y_n),$$
--
--   where the left side is an extended nonnegative expectation and $\mathbb E\,G(Y_n)$ is the extended expectation of the definition layer (it may be $+\infty$, in which case the bound is trivial).
--
--   This is the discrete-time form of inequality (19.2.46) of Corollary 19.6; the continuous-time statement follows by sampling on finer and finer dyadic grids.
-- source:
--   Peskir and Shiryaev, Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), https://doi.org/10.1007/978-3-7643-7390-0, Section 19.2, printed pp. 274-282, Corollary 19.6, eq. (19.2.46)

import Definitions.hex_1f.hex_4c.Def_PeskirShiryaev_SharpInequalities_submartingaleSetting
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PeskirShiryaev.SharpInequalities

theorem discrete_maximal_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ)
    (Y : ℕ → Ω → ℝ) (hY : Submartingale Y 𝒢 P) (x : ℝ) (hx : 0 ≤ x)
    (h0 : ∀ᵐ ω ∂P, Y 0 ω = x) (hnn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ Y n ω)
    (k : LogCost) (c : ℝ) (hc : 1 < c) (n : ℕ) :
    ((∫⁻ ω, ⨆ j, ⨆ (_ : j ≤ n), ENNReal.ofReal (Y j ω) ∂P : ℝ≥0∞) : EReal) ≤
      (boundConstant k x c : EReal) + (c : EReal) * costExpectation P k (Y n) := by sorry

end PeskirShiryaev.SharpInequalities
