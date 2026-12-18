-- Prove2me | Theorems.hex_0e.hex_18.Thm_PersuadeLearn_lemma_11
-- name    : PersuadeLearn.lemma_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:47.141091+00:00
-- url     : https://prove2.me/theorems/0e186545-e1ee-5174-b13b-09f069b49976
-- title:
--   Lemma 11 — the sender's value is monotone in domination
-- statement:
--   Let $\sigma$ represent the random walk on $\Gamma$, let $\mu_1,\mu'_1$ be positive finite measures supported on $\Gamma$ with $\mu'_1\preceq_D\mu_1$, and let $T\in\mathbb N\cup\{\infty\}$ and $w$ be admissible. Then the optimal value $v_T$ of the sender's (mass-elimination) problem from $\mu'_1$ is at most that from $\mu_1$.
--
--   Differences from the source:
--   - reading: "the optimal policy under X yields a higher payoff than the optimal policy under X′" → v_T(μ′_1) ≤ v_T(μ_1), values as suprema; reason: no existence of optimal policies is presupposed
--   - reading: random walks X, X′ with initial laws μ_1, μ′_1 → positive finite initial measures on Γ, every horizon and every admissible weight sequence; reason: the proof of Theorem 2 applies the lemma to μ_2 − ν_2
--   - encoding: random-walk kernel σ defined on Γ → any probability kernel on [0,1] with the random-walk values on Γ; reason: the walk never leaves Γ, so nothing depends on the values off Γ
--   - encoding: ν̄_t ≥ l in the reformulated problem (Lemma 1) → ∫x dν_t ≥ l·|ν_t|, so ν_t = 0 is allowed; reason: the mean is undefined for |ν_t| = 0; the zero measure is the step that stops with probability 0
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Lemma 11, p. 26 (PDF 26)

import Mathlib
import Definitions.hex_f5.hex_c2.Def_PersuadeLearn_Stopping
import Definitions.hex_d8.hex_1f.Def_PersuadeLearn_Domination
import Definitions.hex_e5.hex_d9.Def_PersuadeLearn_Grid

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Lemma 11 (arXiv:2407.13964v1, Lemma 11, p. 26 (PDF 26)). Let `X`, `X'` be two random walks
on `Γ` with the same kernel `σ` and initial measures `μ_1`, `μ'_1`. If `μ_1` dominates
`μ'_1` (`μ'_1 ⪯_D μ_1`), then the sender's optimal payoff under `X` is at least her optimal
payoff under `X'`.

**Formalization Note.** `μ_1, μ'_1` are positive finite measures on `Γ` (the proof of Theorem 2
applies the lemma to `μ_2 − ν_2`), and the optimal payoff is the value `v_T` of the
mass-elimination problem (Lemma 1), a supremum, so no existence of an optimal policy is
presupposed. Every horizon and every admissible weight sequence is covered. -/
theorem lemma_11 (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (Γ : Grid) (hΓ : Γ.WF)
    (σ : Kernel Belief Belief) (hσ : IsRandomWalkKernel Γ σ) (T : ℕ∞) (w : ℕ → ℝ)
    (hw : IsAdmissibleWeights T w) (μ₁ μ₁' : Measure Belief) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₁'] (hμ : μ₁ Γ.ptsᶜ = 0) (hμ' : μ₁' Γ.ptsᶜ = 0) (h : DomLE μ₁' μ₁) :
    measValue l (fun _ => σ) T w μ₁' ≤ measValue l (fun _ => σ) T w μ₁ := by sorry

end PersuadeLearn
