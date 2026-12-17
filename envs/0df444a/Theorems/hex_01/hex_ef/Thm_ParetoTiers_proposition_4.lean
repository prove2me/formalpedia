-- Prove2me | Theorems.hex_01.hex_ef.Thm_ParetoTiers_proposition_4
-- name    : ParetoTiers.proposition_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:16.967354+00:00
-- url     : https://prove2.me/theorems/01efe11b-aefa-5250-9f37-33a3a259b7cf
-- title:
--   Proposition 4 — insurance: no two-tier Pareto improvement; under (B) a three-tier strict one exists
-- statement:
--   In the insurance model ($c:[\underline r,\bar r]\to\mathbb R_{++}$ continuous and increasing, $C=c\circ G^{-1}$, uniform coverage $Q_0\in(0,1)$, $\mathcal F=\{F\in\Delta([0,1]):\int_0^1CF^{-1}\le Q_0\int_0^1C\}$): no $F\in\mathcal F$ with $|\mathrm{supp}(F)|=2$ is a Pareto improvement over uniform coverage $\delta_{Q_0}$; and under condition (B), $\bar r/c(\bar r)>\underline r/c(\underline r)$, some $F\in\mathcal F$ with $|\mathrm{supp}(F)|=3$ is a strict Pareto improvement.
--
--   Differences from the source: none.
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Proposition 4, Section 4.4, p. 25 (proof in Appendix A.4)

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
import Definitions.hex_67.hex_3d.Def_ParetoTiers_Insurance

namespace ParetoTiers

open MeasureTheory

/-- **Proposition 4** (Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2,
arXiv:2609.22652v1, Proposition 4, Section 4.4, p. 25, PDF 26; proof in Appendix A.4). There does
not exist a two-tier Pareto improvement over uniform coverage. However, under condition (B), there
exists a three-tier strict Pareto improvement.

**Formalization Note.** The model: types `G` (`TypeDist`), cost `c : [r_, r̄] → ℝ₊₊` continuous and
increasing (`IsCostFn`), uniform coverage `Q0 ∈ (0,1)`, the feasible set
`{F ∈ Δ([0,1]) : ∫_0^1 C F⁻¹ ≤ Q0 ∫_0^1 C}` with `C = c ∘ G⁻¹` (`insuranceFeasible`). Improvements
are measured against uniform coverage `δ_{Q0}`. The two-tier clause has no condition (B); the
three-tier clause assumes (B) (`r̄/c(r̄) > r_/c(r_)`) and asserts a strict Pareto improvement. -/
theorem proposition_4 (T : TypeDist) (c : ℝ → ℝ) (hc : IsCostFn T c) (Q0 : ℝ)
    (hQ0 : Q0 ∈ Set.Ioo 0 1) :
    (∀ F ∈ insuranceFeasible T c Q0, numTiers F = 2 → ¬ IsPIOver T Q0 F) ∧
    (ConditionB T c → ∃ F ∈ insuranceFeasible T c Q0, numTiers F = 3 ∧
      IsStrictPIOver T Q0 F) := by sorry

end ParetoTiers
