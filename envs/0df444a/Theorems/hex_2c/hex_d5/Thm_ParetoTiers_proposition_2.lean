-- Prove2me | Theorems.hex_2c.hex_d5.Thm_ParetoTiers_proposition_2
-- name    : ParetoTiers.proposition_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:15.458482+00:00
-- url     : https://prove2.me/theorems/2cd5c6c9-fe7a-5bf8-930a-dee6713f3055
-- title:
--   Proposition 2 — waiting lines: a deterministic three-line strict improvement exists, two lines never suffice
-- statement:
--   In the waiting-line model ($\lambda,\mu>0$, $\rho=\lambda/\mu<1$, $v$ as in Section 2.1, $w:(0,1)\to[\underline t,\bar t]$ continuously differentiable, increasing, convex, $0\le\underline t<\bar t<1$, laissez-faire $Q_0=v(1-w(\rho))$): some deterministic design with three lines makes $F_{(3,m,s)}$ a strict Pareto improvement over the laissez-faire outcome, and no deterministic design with at most two lines makes $F_{(K,m,s)}$ a Pareto improvement.
--
--   Differences from the source:
--   - reading: a mechanism using only deterministic assignments to K lines → the implementing mechanism of F_(K,m,s) for a deterministic line design (K, m, s); reason: a deterministic design (K, m, s) induces exactly F_(K,m,s) (p. 20); Appendix A.2 (PDF 34–36) proves both clauses for these distributions
--   - reading: Section 4.2 (p. 20): quality v(1 − w(ρ_i)) "as in the lane-pricing application" (no separate hypotheses on v) → IsQualityMap v: v maps ℝ₊ into [0,1], C¹, strictly increasing, concave, v 0 = 0; reason: Section 4.2 takes v from the lane-pricing application, i.e. Section 2.1's v : ℝ₊ → [0,1] with v(0) = 0 (p. 6)
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Proposition 2, Section 4.2, p. 21 (proof in Appendix A.2)

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
import Definitions.hex_00.hex_3d.Def_ParetoTiers_LineModel

namespace ParetoTiers

open MeasureTheory

/-- **Proposition 2** (Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2,
arXiv:2609.22652v1, Proposition 2, Section 4.2, p. 21, PDF 22; proof in Appendix A.2). There
exists a mechanism using only deterministic assignments to three lines that strictly
Pareto-improves on the laissez-faire outcome. No mechanism using only deterministic assignments to
at most two lines can be a Pareto improvement.

**Formalization Note.** The model: arrival rate `λ > 0`, capacity `μ > 0`, `ρ = λ/μ < 1`; `v` with
the standing assumptions of Section 2.1 (`IsQualityMap`); `w : (0,1) → [t_, t̄]` continuously
differentiable, increasing, convex, `0 ≤ t_ < t̄ < 1` (`LineCongestion`). Deterministic assignments
to `K` lines are the implementing mechanism of `F_(K,m,s) = Σ_i m_i δ_{v(1 − w(ρ_i))}` for a design
`(K, m, s)` (`IsLineDesign`: positive shares, loads `ρ_i = ρ m_i/s_i < 1`). The laissez-faire
outcome is `δ_{Q0}`, `Q0 = v(1 − w(ρ))`. Both clauses are stated: some three-line design is a strict
improvement for every type; no design with `K ≤ 2` lines is a Pareto improvement. -/
theorem proposition_2 (T : TypeDist) (v w : ℝ → ℝ) (tlo thi : ℝ) (hv : IsQualityMap v)
    (hw : LineCongestion w tlo thi) (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu)
    (hρ : lam / mu < 1) :
    (∃ m s : Fin 3 → ℝ, IsLineDesign lam mu 3 m s ∧
      IsStrictPIOver T (lineQ0 v w lam mu) (lineDist v w lam mu 3 m s)) ∧
    (∀ K : ℕ, K ≤ 2 → ∀ m s : Fin K → ℝ, IsLineDesign lam mu K m s →
      ¬ IsPIOver T (lineQ0 v w lam mu) (lineDist v w lam mu K m s)) := by sorry

end ParetoTiers
