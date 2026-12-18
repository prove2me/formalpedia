-- Prove2me | Theorems.hex_30.hex_af.Thm_SelectionBiasReg_lemma_5_9
-- name    : SelectionBiasReg.lemma_5_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:06.378302+00:00
-- url     : https://prove2.me/theorems/30afac4e-5758-5ccd-a913-6c778c29e2ba
-- title:
--   Lemma 5.9 — the DNV index restriction fails for a survival-set truncation instance
-- statement:
--   For some $D^\star\in D_T$, $f\in F_T$, $s\in S_T$ and $Q=N(0,1)$ (Example 5.8, $\mathcal X=\{0,1\}$), there is no function $\lambda$ with $E[Y\mid X=x,D=1]=f(x)+\lambda(p(x))$ for $D^\star$-a.e. $x$.
--
--   Differences from the source:
--   - generalization: the index restriction of Assumption 2 (with $C^1$ $\lambda$) fails → no function $\lambda:\mathbb R\to\mathbb R$ at all satisfies it; reason: a stronger conclusion that implies the paper's
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Lemma 5.9, p. 33

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a8.hex_b3.Def_SelectionBiasReg_DNV

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Lemma 5.9** (Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Lemma 5.9, p. 33). The
index restriction in Assumption 2 fails for some instances arising from `(F_T, S_T, D_T, Q_T)`
(Example 5.8).

**Formalization Note.** Stated at full strength: for some `D⋆ ∈ D_T`, `f ∈ F_T`, `s ∈ S_T` and
`Q = N(0, 1)`, there is no function `λ : ℝ → ℝ` whatsoever (not only no `C¹` one) with
`E[Y | X = x, D = 1] = f(x) + λ(p(x))` for `D⋆`-a.e. `x`, where `p = p_θ` and
`E[Y | X = x, D = 1] = m_θ(x)` are the propensity score and selected mean of the instance. -/
theorem lemma_5_9 :
    ∃ μ ∈ truncD, ∃ f ∈ truncF, ∃ s ∈ truncS,
      ¬ ∃ lam : ℝ → ℝ, ∀ᵐ x ∂μ,
        selectedMean (⟨f, s, μ, gaussDensity 1⟩ : Tuple TruncX) x =
          f x + lam (propensity (⟨f, s, μ, gaussDensity 1⟩ : Tuple TruncX) x) := by sorry

end SelectionBiasReg
