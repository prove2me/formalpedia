-- Prove2me | Theorems.hex_3d.hex_5e.Thm_DynPrincipalAgent_HJB_stopped_state_progressive_version
-- name    : DynPrincipalAgent.HJB.stopped_state_progressive_version
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:52:57.949845+00:00
-- url     : https://prove2.me/theorems/3d5e0711-836e-5882-9ec1-db616f731163
-- title:
--   A progressive version of the stopped state $\mathcal X_\tau$
-- statement:
--   Let Assumption 2.2 hold and let $(\eta,Z)\in\mathcal A^\theta_{t,x}$, with $J$ a continuous version of $\int Z\,dB$ and continuation value $\mathcal X=\mathcal X^{\theta;t,x,\eta,Z}$ of (2.14). Let $\tau$ be an $\mathbb F^t$-stopping time with $t\le\tau\le T$. Then there is a random variable $\xi$ with
--   $$
--   \xi=\mathcal X_\tau\quad\text{almost surely},
--   $$
--   such that the process $s\mapsto\mathbf 1_{\{\tau<s\}}\,\xi$ is $\mathbb F^t$-progressively measurable. In other words, $\mathcal X_\tau$ has a version that is measurable with respect to the $\sigma$-field of events strictly after $\tau$.
--
--   The paper uses this tacitly whenever a new contract is started at a random time $\tau$ from the random state $\mathcal X_\tau$: the random version of Lemma 3.4 in Remark 3.5, the contract (4.13) of Lemma 4.7, (4.15), and the quitting sequences (5.8).
--
--   **Formalization Note.** The filtration $\mathbb F^t$ is not completed and $J$ is only almost surely continuous. Therefore $\mathcal X_\tau$ itself need not have this measurability, and the version is constructed explicitly.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, p. 14, Remark 3.5 (random version of Lemma 3.4, construction (3.6)).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem stopped_state_progressive_version {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T) :
    ∃ ξ : Ω → ℝ,
      (∀ i, StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0)) ∧
      ∀ᵐ ω ∂S.P, ξ ω = M.fwd θ t x η Z J (τ ω) ω := by sorry
end DynPrincipalAgent.HJB
