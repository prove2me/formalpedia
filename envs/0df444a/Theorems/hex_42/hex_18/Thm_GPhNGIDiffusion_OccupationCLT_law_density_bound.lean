-- Prove2me | Theorems.hex_42.hex_18.Thm_GPhNGIDiffusion_OccupationCLT_law_density_bound
-- name    : GPhNGIDiffusion.OccupationCLT.law_density_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:17:21.942257+00:00
-- url     : https://prove2.me/theorems/4218dd00-47fb-5abd-9b6e-963967f8baa1
-- title:
--   Uniform Lebesgue density bound for the law of $X^x_t$, $t>0$
-- statement:
--   Let $X^x$ be the solution of the limiting diffusion (1.1),
--
--   $$
--   dX^x_t=g(X^x_t)\,dt+\sigma\,dB_t,\qquad X^x_0=x\in\mathbb R^d,
--   $$
--
--   with globally Lipschitz drift $g$ and nondegenerate $\sigma$, driven by a standard $d$-dimensional Brownian motion $B$. For every time $t>0$ there is a constant $C_t<\infty$, independent of the initial point $x$, such that for every Borel set $S\subseteq\mathbb R^d$
--
--   $$
--   \mathbb P\big(X^x_t\in S\big)\ \le\ C_t\,\mathrm{Leb}(S).
--   $$
--
--   In particular, every transition probability $P_t(x,\cdot)$, $t>0$, is absolutely continuous with respect to Lebesgue measure, with density bounded by $C_t$.
--
--   This is what makes the essential-supremum norm $\|h\|_\infty$ used in the paper meaningful. If $h=\tilde h$ Lebesgue-a.e., then $P_th=P_t\tilde h$ for every $t>0$, and also $\mu(h)=\mu(\tilde h)$, because the invariant measure $\mu=\mu P_t$ inherits the bound. Hence the Stein solution $f$ in (3.2) depends on $h$ only through its Lebesgue class, as required by Proposition 3.1 and Theorem 1.3.
--
--   **Formalization Note** The law is the push-forward measure `P.map (X x t)`, and the bound is stated set-wise as `P.map (X x t) S ≤ C • volume S`.
-- source:
--   Jin, Pang, Xu, Xu, arXiv:2209.07361v1. Auxiliary to Proposition 3.1 (p. 12) and Theorem 1.3 (p. 4), where §1.4 defines ∥h∥_∞ as the essential supremum. It is the strong-Feller / absolute-continuity property of the nondegenerate diffusion (1.1) used implicitly in Lemma A.1 and Proposition 3.1.

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

theorem law_density_bound {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (t : ℝ≥0) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E d, ∀ S : Set (E d), MeasurableSet S →
      P.map (X x t) S ≤ ENNReal.ofReal C * volume S := by sorry

end GPhNGIDiffusion.OccupationCLT
