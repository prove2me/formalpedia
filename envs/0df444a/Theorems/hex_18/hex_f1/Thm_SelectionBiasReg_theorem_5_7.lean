-- Prove2me | Theorems.hex_18.hex_f1.Thm_SelectionBiasReg_theorem_5_7
-- name    : SelectionBiasReg.theorem_5_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:28.145055+00:00
-- url     : https://prove2.me/theorems/18f1a1f4-6880-5ab7-b33b-8d0d877c0119
-- title:
--   Theorem 5.7 — the Das–Newey–Vella class satisfies Condition 1
-- statement:
--   For every common support $\mathcal X\subseteq\mathbb R^k\times\mathbb R$ (covariates $x=(w,z)$) and normalization point $x_0$, the joint class $\Theta_{DNV}$ satisfies Condition 1.
--
--   Differences from the source:
--   - encoding: $p$ continuously differentiable and $\partial_z p\ne0$ on $\mathrm{supp}(D_X)$ → a version $\tilde p$ agreeing a.e. with $p_\theta$ is $C^1$ on $\mathcal X$ (`ContDiffOn`) with nonzero derivative within $\mathcal X$ in direction $(0,1)$; reason: the propensity score is a.e.-defined; at interior points these are the usual notions
--   - encoding: $E[Y\mid X=x,D=1]$ in the index restriction → the selected mean $m_\theta$ with $y\,k_\theta(x,y)$ integrable for a.e. $x$; reason: the index restriction presupposes a finite conditional mean
--   - encoding: $x=(w,z)\in\mathcal X\subseteq\mathbb R^d$, continuous distribution function → $\mathbb R^k\times\mathbb R$; continuity of $t\mapsto D_X(\{x\le t\})$ componentwise; reason: Lean convention; same instances
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Theorem 5.7, p. 33

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_a8.hex_b3.Def_SelectionBiasReg_DNV

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Theorem 5.7** (Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Theorem 5.7, p. 33).
The joint concept class `Θ_DNV` satisfies Condition 1.

**Formalization Note.** `Θ_DNV` is defined for a common support `Xs ⊆ ℝ^k × ℝ` (covariates
`x = (w, z)`, `z ∈ ℝ`) and a normalization point `x₀` (`thetaDNV`); the statement holds for every
choice of them. -/
theorem theorem_5_7 {k : ℕ} (Xs : Set (DNVSpace k)) (x₀ : DNVSpace k) :
    Condition1 (thetaDNV Xs x₀) := by sorry

end SelectionBiasReg
