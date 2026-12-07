-- Prove2me | Theorems.hex_3b.hex_41.Thm_ExitGamePrivate_proposition_4_10
-- name    : ExitGamePrivate.proposition_4_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-10-31T04:26:18.316279+00:00
-- url     : https://prove2.me/theorems/3b410f04-f04d-470f-a15c-366698082ab7
-- title:
--   Proposition 4.10 — $v$ is continuous and the first entry time to the closed set $\mathcal S^\theta_{\tilde v}$ is optimal
-- statement:
--   Throughout, $X^x$ is the diffusion (2.1) started at $x\in\mathcal I=(x_L,x_U)$, and the setting of §2 together with Assumptions 2.3, 2.4, 3.1 and 4.1 is in force (the standing assumptions of §4).
--
--   Fix $\theta\in[\theta_L,\theta_U]$. Then:
--   1. the value function $v(x,a;\theta)$ of (4.15) is continuous in $(x,a)\in\mathcal I\times[0,\infty)$;
--   2. the stopping set $\mathcal S^\theta_{\tilde v}=\{(x,a)\in\mathcal I\times[0,\infty):\tilde v(x,a;\theta)=0\}$ is closed (relative to $\mathcal I\times[0,\infty)$);
--   3. for every $(x,a)\in\mathcal I\times[0,\infty)$, the first entry time
--   $$\sigma^*=\inf\{t\ge0:(X_t,A_t)\in\mathcal S^\theta_{\tilde v}\}$$
--   of $(X^x,A^{x,a})$ is an $(\mathcal F_t)$-stopping time that attains the supremum in (4.15).
--
--   Continuity is not standard here because $\lambda$ is discontinuous and $(X,A)$ is not known to be Feller; it is what allows the stopping set to be identified in Lemmas 4.12–4.14.
--
--   Differences from the source:
--   - reading: S^θ_ṽ = {(x, a) ∈ 𝓘 × [0, ∞] : ṽ(x, a; θ) = 0} → a ranges over [0, ∞); reason: A is finite, ṽ is defined only for finite a, and the first sentence of the proposition, §4.5 (p.17) and Corollary 4.15 all use 𝓘 × [0, ∞)
--   - encoding: "is a closed set" → closure S ∩ (𝓘 × [0, ∞)) ⊆ S, i.e. closed in 𝓘 × [0, ∞); reason: S is a subset of 𝓘 × [0, ∞), and 𝓘 is open
--   - encoding: "an optimal stopping time for v(x, a; θ) is σ*" → σ* (hittingAfter of S^θ_ṽ by (Xˣ, A^{x,a})) is an (Fₜ)-stopping time and its objective in (4.15) equals v(x, a; θ), for every (x, a) ∈ 𝓘 × [0, ∞); reason: definition of an optimal stopping time
--   - reading: the process (Aₜ) of Proposition 4.6, constructed as A⁰ = lim_{ε↓0} A^ε from (4.35)–(4.36) (p.26), with A^{x,a} its version started at (x, a) (p.16) → Model.Asol α x a: the pathwise supremum of all Carathéodory solutions of (4.13) along Xˣ(ω) started at a (the largest solution); reason: the paper identifies A⁰ as the largest Carathéodory solution (Remark 4.7, p.16; p.32); every solution lies below each A^ε by comparison and A⁰ solves (4.13) a.s., so the two agree a.s.; (4.35) itself needs α^{−1} outside [α(θ_L), α(θ_U)], where it is undefined
--   - encoding: a complete probability space (Ω, F, P) with a filtration (Fₜ) satisfying the usual conditions and an (Fₜ)-Brownian motion W (p.5) → EntropyMFG.Enhanced.BrownianOn P 𝔽 W T for every horizon T > 0 (P-null sets in F₀, right-continuity, Gaussian increments independent of the past); time is ℝ and the filtration is restricted to ℝ≥0 for stopping times; reason: the reused platform definitions index time by ℝ on finite horizons; requiring them on every horizon is the infinite-horizon setting of the paper
--   - encoding: Xˣ is the unique strong solution of (2.1) from x, with values in 𝓘 = (x_L, x_U) whose boundaries are not attainable (p.5) → a family X with X x a StrongSolution of (2.1) from x on every [0, T] and, almost surely, Xˣₜ ∈ 𝓘 for all t ≥ 0; x_L, x_U ∈ [−∞, ∞] with 𝓘 nonempty; reason: strong solutions are indistinguishable under Assumption 2.4, so a statement for every such family is the statement for the paper's Xˣ; nonemptiness only excludes an empty state space
--   - encoding: stopping times τ, discount e^{−rτ}, integrals ∫_0^τ → WithTop ℝ≥0-valued stopping times (Mathlib IsStoppingTime), disc r ⊤ = 0, set integrals over the window [0, τ); reason: same values; τ = ∞ is allowed and pays e^{−r·∞} = 0 as in the paper
--   - encoding: φ is the decreasing fundamental solution of (𝓛_X − r)φ = 0 with 𝓛_X = ½σ²(x)∂² + µ(x)∂ (p.8) → φ_c(x) = Eₓ[e^{−rH_c}] for x ≥ c and 1/E_c[e^{−rH_x}] for x < c (H_y the hitting time of y), with a reference point c ∈ 𝓘 as a parameter; reason: φ is determined only up to a positive factor (Borodin–Salminen II.10); Assumption 3.1 and (3.6) depend on φ only through quantities invariant under that factor; σ² in (3.3) is b², and no generator appears in the Lean
--   - encoding: α(θ) is defined in Assumption 3.1(ii) as the unique maximiser of a_θ → α is an argument constrained by Assumption3_1: on [θ_L, θ_U] it is the unique maximiser of a_θ; reason: the constraint determines α on [θ_L, θ_U], the only values that enter
--   - encoding: Assumption 2.3: D, M : 𝓘 → [0, ∞) continuous, increasing, bounded, M > D, inf_{x∈𝓘} m(x) > θ_U, r > 0 (p.6) → Assumption2_3 with the infimum condition written as ∃ κ > θ_U with m ≥ κ on 𝓘; reason: equivalent conditions; avoids a real sInf
--   - encoding: Assumption 4.1 with Assumption 2.2: the exit values have the common CDF F, continuous and strictly increasing on the support [θ_L, θ_U] → Assumption4_1: F continuous, strictly increasing on [θ_L, θ_U], F = 0 on (−∞, θ_L], F = 1 on [θ_U, ∞); reason: these are exactly the CDFs of continuous laws with support [θ_L, θ_U] that are strictly increasing there; the type spaces themselves do not occur in this statement
-- source:
--   Kwon & Palczewski, Exit Game with Private Information, arXiv:2210.01610v2, Proposition 4.10, p.17

import Mathlib
import Definitions.hex_c7.hex_19.Def_ExitGamePrivate_BestResponse

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ExitGamePrivate

/-- **Proposition 4.10** (arXiv:2210.01610v2, p.17). "The value function v(x, a; θ) is continuous in
(x, a) ∈ 𝓘 × [0, ∞). Furthermore, an optimal stopping time for v(x, a; θ) is
σ* = inf{t ≥ 0 : (Xₜ, Aₜ) ∈ S^θ_ṽ}, where S^θ_ṽ = {(x, a) ∈ 𝓘 × [0, ∞] : ṽ(x, a; θ) = 0} is a closed
set."

For `θ ∈ [θ_L, θ_U]` under the standing assumptions of §4: `v(·, ·; θ)` is continuous on
`𝓘 × [0, ∞)`; `S^θ_ṽ` is closed in `𝓘 × [0, ∞)`; and for every `(x, a) ∈ 𝓘 × [0, ∞)` the first
entry time `σ*` of `(Xˣ, A^{x,a})` into `S^θ_ṽ` is an `(Fₜ)`-stopping time attaining the supremum
in (4.15).

**Formalization Note** `𝓘 × [0, ∞]` is read as `𝓘 × [0, ∞)` (see `Model.Sstop`); relative
closedness is `closure S ∩ (𝓘 × [0, ∞)) ⊆ S`. -/
theorem proposition_4_10 {Ω : Type*} [MeasurableSpace Ω] (G : Model Ω) (c : ℝ) (α : ℝ → ℝ)
    (hG : G.Standing c α) (θ : ℝ) (hθ : θ ∈ Icc G.θL G.θU) :
    ContinuousOn (fun p : ℝ × ℝ => G.v α p.1 p.2 θ) (G.I ×ˢ Ici 0) ∧
      closure (G.Sstop α θ) ∩ (G.I ×ˢ Ici 0) ⊆ G.Sstop α θ ∧
      ∀ x ∈ G.I, ∀ a : ℝ, 0 ≤ a →
        IsStoppingTime G.filt (hittingAfter
          (fun (t : ℝ≥0) ω => (G.X x (t : ℝ) ω, G.Asol α x a (t : ℝ) ω)) (G.Sstop α θ) 0) ∧
        G.vObj α x a θ (hittingAfter
          (fun (t : ℝ≥0) ω => (G.X x (t : ℝ) ω, G.Asol α x a (t : ℝ) ω)) (G.Sstop α θ) 0) =
          G.v α x a θ := by sorry

end ExitGamePrivate
