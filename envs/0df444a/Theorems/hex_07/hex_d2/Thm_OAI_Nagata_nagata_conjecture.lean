-- Prove2me | Theorems.hex_07.hex_d2.Thm_OAI_Nagata_nagata_conjecture
-- name    : OAI.Nagata.nagata_conjecture
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T09:26:36.996837+00:00
-- url     : https://prove2.me/theorems/07d2c38f-5580-5fcb-9339-4a310196c5ca
-- title:
--   Theorem 1.1 — Nagata's conjecture for effective plane curves
-- statement:
--   OpenAI, p. 1: “**Theorem 1.1.** For every integer $r \ge 10$, there is a countable union $E_r$ of proper Zariski-closed subsets of $U_r$, with nonempty complement, such that the following holds for every tuple $(p_1, \dots, p_r) \notin E_r$. If $C$ is a nonzero effective plane curve of degree $d \ge 1$ and $m_1, \dots, m_r \in \mathbb{Z}_{\ge 0}$ satisfy $\mathrm{mult}_{p_i} C \ge m_i$, then $d\sqrt{r} > \sum_{i=1}^{r} m_i$.”
--
--   The statement: for every $r \ge 10$ there is a sequence of sets $E_0, E_1, \dots$ of ordered tuples of $r$ distinct points of $\mathbb{P}^2(\mathbb{C})$, each Zariski closed in $U_r$ and not equal to $U_r$, such that some tuple lies in none of them, and every tuple $p$ in none of them satisfies: for every effective plane curve $C$ (a nonzero formal sum of irreducible plane curves, `Workers.W10.EffectivePlaneCurve`) and every $m_1, \dots, m_r \in \mathbb{N}$ with $m_i \le$ `W15.curveOrdinaryMultiplicity C p_i`, $\sum_i m_i < \deg C \cdot \sqrt{r}$, where $\deg C$ is `Workers.W10.curveDegree`. The exceptional sets are chosen before the curve and the multiplicities. The definitions are those of the bundles `Def_Nagata` and `Def_NagataCurves`.
--
--   *Formalization note.* The degree and multiplicity of $C$ are those of an equation of $C$ chosen using the published theorem [`OAI.Nagata.Workers.W30.exists_positive_degree_equation_of_homogeneous_cycle`](https://prove2.me/theorems/4e1f30ca-71a6-4343-b765-f42b8bf48600), and the multiplicity at $p_i$ is read in one chosen affine chart containing $p_i$; the statement does not assert that other charts give the same number.
-- source:
--   OpenAI, Nagata's conjecture for plane curves, OpenAI Math Release preprint, September 23, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Nagatas-Conjecture-for-Plane-Curves-September-23-2026/main.pdf, p. 1, Theorem 1.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Nagata.lean (result family 039), Apache License 2.0

import Definitions.hex_4c.hex_9a.Def_NagataCurves

open scoped BigOperators

namespace OAI.Nagata
open ProjectiveGeometry

theorem nagata_conjecture :
    ∀ count : ℕ, 10 ≤ count →
      ∃ exceptional : ℕ → Set (OrderedDistinctPoints count),
        (∀ index, IsConfigurationZariskiClosed (exceptional index) ∧
          exceptional index ≠ Set.univ) ∧
        (∃ points : OrderedDistinctPoints count, ∀ index, points ∉ exceptional index) ∧
        ∀ points : OrderedDistinctPoints count, (∀ index, points ∉ exceptional index) →
          ∀ curve : Workers.W10.EffectivePlaneCurve, ∀ multiplicities : Fin count → ℕ,
            (∀ index, multiplicities index ≤ W15.curveOrdinaryMultiplicity curve (points.val index)) →
            (∑ index, (multiplicities index : ℝ)) <
              (Workers.W10.curveDegree curve : ℝ) * Real.sqrt (count : ℝ) := by
  sorry

end OAI.Nagata
