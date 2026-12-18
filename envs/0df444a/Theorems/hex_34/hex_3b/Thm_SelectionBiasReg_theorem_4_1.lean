-- Prove2me | Theorems.hex_34.hex_3b.Thm_SelectionBiasReg_theorem_4_1
-- name    : SelectionBiasReg.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:48.167489+00:00
-- url     : https://prove2.me/theorems/343bf86c-df7d-598b-adee-42b9f5a8e11e
-- title:
--   Theorem 4.1 — Condition 1 characterizes identifiability of $f^\star$
-- statement:
--   Fix a joint concept class $\Theta\subseteq F\times S\times D\times Q$ whose noise components have densities with respect to Lebesgue measure. Then $\Theta$ enables identification of $f^\star$ (up to $D^\star$-a.e. equivalence) from censored data if and only if $\Theta$ satisfies Condition 1. Both directions are stated.
--
--   Differences from the source:
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
--   - encoding: identification map $\psi$ on realizable distributions → $\psi$ on all measures on $\mathcal X\times(\mathbb R\cup\{\emptyset\})$; reason: values off realizable laws are irrelevant
--   - encoding: outcome space $\mathbb R\cup\{\emptyset\}$ → `Option ℝ` (`none` $=\emptyset$); reason: Lean convention; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Theorem 4.1, p. 15

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Theorem 4.1 (Characterization)** (Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled
Estimation, arXiv:2609.38608v1, Theorem 4.1, p. 15). Fix a joint concept class
`Θ ⊆ F × S × D × Q` whose noise components have Lebesgue densities. Then `Θ` enables
identification of `f⋆` (up to `D⋆`-a.e. equivalence) from censored data (Problem 1) if and only
if `Θ` satisfies Condition 1.

**Formalization Note.** The feature space `X` is an arbitrary measurable space (Definition 4).
Every tuple satisfies the standing assumptions of Definition 4 (`f` measurable, `s` jointly
measurable with values in `[0, 1]`, `D` a probability measure, the noise law given by a Lebesgue
probability density `q`). Both directions are stated. -/
theorem theorem_4_1 {X : Type*} [MeasurableSpace X] (Θ : Set (Tuple X))
    (hΘ : ∀ θ ∈ Θ, θ.WellFormed) :
    EnablesIdentification Θ ↔ Condition1 Θ := by sorry

end SelectionBiasReg
