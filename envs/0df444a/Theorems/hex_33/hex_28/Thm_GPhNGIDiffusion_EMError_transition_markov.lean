-- Prove2me | Theorems.hex_33.hex_28.Thm_GPhNGIDiffusion_EMError_transition_markov
-- name    : GPhNGIDiffusion.EMError.transition_markov
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:12:16.474764+00:00
-- url     : https://prove2.me/theorems/3328973d-2ad5-5265-ae27-49fdb1cfaf61
-- title:
--   Markov property (Chapman–Kolmogorov) for the additive-noise diffusion
-- statement:
--   The transition function of an additive-noise SDE with Lipschitz drift is a Markov semigroup.
--
--   Let $b:\mathbb R^d\to\mathbb R^d$ be globally Lipschitz, let $\sigma$ be a $d\times d$ matrix, and let $P_t(x,\cdot)$ be the transition function of
--   $$dX_t=b(X_t)\,dt+\sigma\,dB_t,$$
--   i.e. on every probability space carrying a standard $d$-dimensional Brownian motion $B$, every continuous solution started at $x$ has law $P_t(x,\cdot)$ at time $t$. Then:
--
--   1. each $P_t(x,\cdot)$ is a probability measure;
--   2. for each $t\ge0$ the map $x\mapsto P_t(x,\cdot)$ is measurable (so $P_t$ is a Markov kernel);
--   3. the Chapman–Kolmogorov equation holds: for all $s,t\ge0$ and $x\in\mathbb R^d$,
--   $$P_{s+t}(x,\cdot)=\int P_s(x,dy)\,P_t(y,\cdot).$$
--
--   This is the (simple) Markov property of the diffusion (1.1) of the mission, used implicitly in Lemma A.1 when the semigroup $P_t$ is iterated along a time skeleton.
--
--   **Formalization Note.** The transition function is the mission predicate `IsTransitionFunction b σ P`; the right-hand side of (3) is `(P s x).bind (P t)`, and measurability in (2) is measurability into the Giry monad `Measure (ℝ^d)`.
-- source:
--   Mission source §1.4, p. 7 (transition function P_t(x,·) of (1.1)); Markov property of SDE solutions: Karatzas–Shreve, Brownian Motion and Stochastic Calculus, Theorem 5.4.20 / Øksendal, Stochastic Differential Equations, Theorem 7.1.2.

import Mathlib
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.EMError

theorem transition_markov {d : ℕ}
    (b : EthierKurtz.SDEState d → EthierKurtz.SDEState d) (K : ℝ≥0) (hb : LipschitzWith K b)
    (σ : Matrix (Fin d) (Fin d) ℝ)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : IsTransitionFunction b σ P) :
    (∀ t x, IsProbabilityMeasure (P t x)) ∧ (∀ t, Measurable (P t)) ∧
      ∀ s t x, P (s + t) x = (P s x).bind (P t) := by sorry

end GPhNGIDiffusion.EMError
