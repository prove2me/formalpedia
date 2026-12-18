-- Prove2me | Theorems.hex_16.hex_03.Thm_UnanimousConsent_figure_1_example
-- name    : UnanimousConsent.figure_1_example
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:39.065481+00:00
-- url     : https://prove2.me/theorems/16035758-0b8f-59ad-b231-4bebf5bf71d1
-- title:
--   Figure 1 example — uniform state, one type: U(E) = 0, while in Ẽ the set [−(1+ε)/2, 1/2] is optimal with U(Ẽ) = ε/4
-- statement:
--   **Figure 1 example** (Section 3). The state is uniform on $[-1,1]$ and the agent has one type. In $E$ the principal's payoff is $1+2\varepsilon$ if $\theta\ge0$ and $-1$ if $\theta<0$; the agent's payoff is $-1-\varepsilon$ if $\theta\ge0$ and $1$ if $\theta<0$. Then $\Theta_1^*(E)=\emptyset$ and $U(E)=0$. In $\tilde E$, which lowers the principal's payoff from $1+2\varepsilon$ to $1-2\varepsilon$ for $\theta\in(1/2,1]$, the binary test with proposal states $\Theta_1^*=[-(1+\varepsilon)/2,1/2]$ is accepted by the agent, the principal's expected payoff from the null states $[-1,-(1+\varepsilon)/2)\cup(1/2,1]$ is strictly negative, the test is optimal, and $U(\tilde E)=\varepsilon/4>U(E)$.
--
--   Formally, for every $\varepsilon\in(0,1]$: both environments satisfy the standing assumptions; $\emptyset$ solves (P\*) in $E$ and $U(E)=0$; $\int_{\Theta_1^*}v\,dG\ge0$; $\int_{\Theta\setminus\Theta_1^*}\tilde u\,dG<0$; $\Theta_1^*$ solves (P\*) in $\tilde E$; $U(\tilde E)=J(\Theta_1^*)=\varepsilon/4$; and $U(E)<U(\tilde E)$.
--
--   Differences from the source:
--   - reading: the text layer reads "[−1+ϵ/2, 1/2]" → Θ*₁ = [−(1 + ε)/2, 1/2] and null states [−1, −(1 + ε)/2) ∪ (1/2, 1]; reason: the page image (PDF 15) shows −(1+ϵ)/2; with −1 + ε/2 the agent's integral is negative and he rejects
--   - reading: ε > 0 (no range given) → every ε ∈ (0, 1]; reason: for ε > 1 the interval leaves Θ; the claims hold for every ε ∈ (0, 1]
--   - reading: "Θ*₁(E) = ∅" → ∅ solves (P*) in E and U(E) = 0; reason: other zero-value feasible sets are also optimal, so this is not uniqueness
--   - encoding: the agent has only one type → Λ = {0}, F = δ₀; v does not depend on λ; reason: the type's value is irrelevant; strict monotonicity in λ is vacuous on a singleton
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Section 3 and Figure 1, p. 14 (PDF 15)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar
import Definitions.hex_f0.hex_02.Def_UnanimousConsent_Examples

open MeasureTheory Set

namespace UnanimousConsent

/-- **Figure 1 example** (Section 3, arXiv:2405.18521v3, p. 14). State uniform on `[−1, 1]`, one
agent type. In `E` the principal's payoff is `1 + 2ε` for `θ ≥ 0` and `−1` for `θ < 0`, the
agent's is `−1 − ε` for `θ ≥ 0` and `1` for `θ < 0`; `Ẽ` lowers the principal's payoff to
`1 − 2ε` on `(1/2, 1]`. For every `ε ∈ (0, 1]`: both environments satisfy the standing
assumptions; in `E`, `Θ₁* = ∅` is optimal and `U(E) = 0`; in `Ẽ`, the agent accepts the
proposal states `[−(1+ε)/2, 1/2]`, the principal's payoff from the null states is strictly
negative, this set solves Problem (P*), and `U(Ẽ) = ε/4 > U(E)`. -/
theorem figure_1_example (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (fig1Env ε).Standing ∧ (fig1EnvTilde ε).Standing ∧
    (fig1Env ε).SolvesPStar ∅ ∧ (fig1Env ε).optValue = 0 ∧
    0 ≤ ∫ θ in Icc (-(1 + ε) / 2) (1 / 2), (fig1EnvTilde ε).v θ 0 ∂uniformPrior ∧
    ∫ θ in stateSpace \ Icc (-(1 + ε) / 2) (1 / 2), (fig1EnvTilde ε).u θ ∂uniformPrior < 0 ∧
    (fig1EnvTilde ε).SolvesPStar (Icc (-(1 + ε) / 2) (1 / 2)) ∧
    (fig1EnvTilde ε).optValue = (fig1EnvTilde ε).J (Icc (-(1 + ε) / 2) (1 / 2)) ∧
    (fig1EnvTilde ε).J (Icc (-(1 + ε) / 2) (1 / 2)) = ε / 4 ∧
    (fig1Env ε).optValue < (fig1EnvTilde ε).optValue := by sorry

end UnanimousConsent
