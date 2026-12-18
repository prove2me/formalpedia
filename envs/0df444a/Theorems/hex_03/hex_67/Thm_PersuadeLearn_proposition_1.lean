-- Prove2me | Theorems.hex_03.hex_67.Thm_PersuadeLearn_proposition_1
-- name    : PersuadeLearn.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:01:13.00175+00:00
-- url     : https://prove2.me/theorems/03671293-f3c2-5a36-90ed-c4cbf4599cea
-- title:
--   Proposition 1 (corrected: ε-grid {nε ≤ 1}) — greedy is sub-optimal for patient senders
-- statement:
--   Let $T=\infty$, $w_t=\delta^t$ and $\frac1{\sqrt2}<\delta<1$. There is $\epsilon'>0$ such that for every $\epsilon\in(0,\epsilon')$ with $l\in\Gamma_\epsilon=\{n\epsilon:n\in\mathbb N_0,\ n\epsilon\le1\}$ there is a probability measure $\mu_1$ on $\Gamma_\epsilon$ such that, for the random walk on $\Gamma_\epsilon$ started from $X_1\sim\mu_1$, a greedy rule exists and some rule in $\mathcal T$ earns strictly more than every greedy rule.
--
--   Differences from the source:
--   - correction: ε-grid {nε : n ∈ ℕ_0, nε < 1} (p. 23) → {nε : n ∈ ℕ_0, nε ≤ 1}; reason: typo: p. 20 defines the grid with nε ≤ 1 and Appendix B uses the grid point 1
--   - reading: δ > 1/√2 → 1/√2 < δ < 1; reason: for T = ∞ the weights must decrease to 0 (standing reading); at δ = 1 the proof's gap δ/2 + δc³/2 − 1/4 − 3c²/4 vanishes
--   - reading: initial prior X_0 ∈ Δ(Γ) → the law μ_1 of X_1, a probability measure on the grid points; reason: Section 4: X_0 = X_1
--   - reading: "the greedy policy is sub-optimal" → a greedy rule exists, and some τ′ ∈ 𝒯 has strictly larger utility than every greedy rule; reason: existence keeps the claim non-vacuous
--   - encoding: random-walk kernel σ defined on Γ → any probability kernel on [0,1] with the random-walk values on Γ (IsMarkovKernel σ also as an instance, implied, to form the path law); reason: the walk never leaves Γ, so nothing depends on the values off Γ
--   - encoding: E[X_t | τ = t] ≥ l (and = l in Definition 3) → E[X_t ; τ = t] ≥ l·P(τ = t) (resp. =), so periods with P(τ = t) = 0 are allowed; reason: the conditional expectation is undefined on null events; Appendix C treats ν_t = 0 as an interval step
--   - encoding: martingale X with kernels σ_t and randomized stopping rules τ_t(x_1,…,x_t) → path law built by Ionescu–Tulcea from X_1 ∼ μ_1 and σ_t; τ_t a measurable [0,1]-valued function of the path depending only on X_1,…,X_t; P(τ = t) and the law of X_t on {τ = t} via the survival product; reason: same objects; the joint law of (τ, X) is determined by the hazards τ_t
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Proposition 1, p. 23 (PDF 23); proof Appendix B, pp. 35–37

import Mathlib
import Definitions.hex_5a.hex_95.Def_PersuadeLearn_Greedy
import Definitions.hex_db.hex_a6.Def_PersuadeLearn_SpecialGrids

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Proposition 1 (arXiv:2407.13964v1, Proposition 1, p. 23 (PDF 23); proof Appendix B,
pp. 35–37). Let `T = ∞`. For every `δ > 1/√2` there is `ε' > 0` such that for every `ε`-grid
`Γ` with `ε < ε'` that contains the threshold `l` there is an initial prior on `Γ` for which the
greedy policy is sub-optimal: some rule in `𝒯` earns strictly more than (every) greedy rule.

**Formalization Note.** `δ < 1` is imposed: for `T = ∞` the weights `δ^t` must decrease to `0`
(standing reading of the weights), and at `δ = 1` the gap `δ/2 + δc³/2 − 1/4 − 3c²/4` of the proof
vanishes. The grid is `Γ_ε = {nε : n ∈ ℕ_0, nε ≤ 1}` (p. 23 prints `nε < 1`; Appendix B uses
the point `1`). "Initial prior `X_0 ∈ Δ(Γ)`" is the law of `X_1` (Section 4: `X_0 = X_1`), a
probability measure on the grid points. Every `ε < ε'` with `l ∈ Γ_ε` is covered. The existence
of a greedy rule is stated so that "sub-optimal" is not vacuous. -/
theorem proposition_1 (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (δ : ℝ) (hδ : 1 / Real.sqrt 2 < δ)
    (hδ1 : δ < 1) :
    ∃ ε' > 0, ∀ ε : ℝ, 0 < ε → ε < ε' → (∃ k : ℕ, l = k * ε) →
      ∃ μ₁ : Measure Belief, IsProbabilityMeasure μ₁ ∧ μ₁ (epsGrid ε).ptsᶜ = 0 ∧
        ∀ (σ : Kernel Belief Belief) [IsMarkovKernel σ], IsRandomWalkKernel (epsGrid ε) σ →
          (∃ τ, IsGreedyRule l μ₁ (fun _ => σ) ⊤ τ) ∧
          ∃ τ', IsFeasibleRule l μ₁ (fun _ => σ) ⊤ τ' ∧
            ∀ τ, IsGreedyRule l μ₁ (fun _ => σ) ⊤ τ →
              ruleValue μ₁ (fun _ => σ) ⊤ (fun t => δ ^ t) τ <
                ruleValue μ₁ (fun _ => σ) ⊤ (fun t => δ ^ t) τ' := by sorry

end PersuadeLearn
