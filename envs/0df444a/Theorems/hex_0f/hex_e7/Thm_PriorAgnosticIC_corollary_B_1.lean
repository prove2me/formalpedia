-- Prove2me | Theorems.hex_0f.hex_e7.Thm_PriorAgnosticIC_corollary_B_1
-- name    : PriorAgnosticIC.corollary_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:27.700058+00:00
-- url     : https://prove2.me/theorems/0fe7357b-619b-551f-adba-cbd9a764d87d
-- title:
--   Corollary B.1 — external-regret guarantees for a basis class yield an IC Bayes $\epsilon$-Nash equilibrium for TV-close beliefs (corrected: $\eta$ is $+\infty$ unless its denominator is positive)
-- statement:
--   Let $T$ agents have beliefs $(\mathcal P^i,\mathcal D^i)$ (with reward models) satisfying Assumptions 4.1 and 4.2 with $(\alpha,\Delta,\rho)$, $\alpha,\Delta>0$, as in Theorem 4.2. Let $\mathcal C$ be a class of temporal beliefs and $\beta\ge0$ such that every $\mathcal D^i$ has some $C^i\in\mathrm{conv}(\mathcal C)$ with $d_{TV}(\mathcal D^i,C^i)\le\beta$. If $\mathcal A$ guarantees expected $C$-weighted external regret $B$ for every $C\in\mathcal C$, then $\mathcal A$ implements an incentive-compatible Bayes $\epsilon$-Nash equilibrium with error for agent $i$ $\epsilon_i=\min\{\eta_\Psi,\eta_\Phi,1\}$, $c_i=2\sqrt{2W_2(\mathcal D^i)\ln(2K)}$, $\eta_\Psi=\dfrac{(B+2\beta+2\rho\Phi(\mathcal D^i)+c_i)(\Delta-2\rho\Psi_{\max}(\mathcal D^i))}{\alpha(\Delta-2\rho\Psi_{\max}(\mathcal D^i)-B-2\beta-c_i)}$, $\eta_\Phi=\dfrac{\Delta(B+2\beta+2\rho\Phi(\mathcal D^i)+c_i)}{\alpha(\Delta-2\rho\Phi(\mathcal D^i)-B-2\beta-c_i)}$, each read as $+\infty$ unless its denominator is positive. (This is Theorem 4.2's error term with $R=B+2\beta$.)
--
--   Differences from the source:
--   - correction: η_Ψ(T), η_Φ(T) are well-defined only if they are positive; otherwise they are interpreted as +∞ → each η is the printed fraction when its denominator is positive and +∞ otherwise; reason: the printed convention is false when Δ̃ = Δ − 2ρΨ_max(D_i) < 0 (numerator and denominator of η_Ψ both negative). Counterexample: K = 2, T = 2, D_i uniform on {1, 2} (Ψ_max = Φ = W_2 = 1/2), P_i = ½δ_{µ≡(1,0)} + ½δ_{µ≡(0,1)} with deterministic rewards, α = Δ = 1/2, ρ = 1 (Δ̃ = −1/2); the algorithm recommends b at t = 1 and a at t = 2 iff it observed u_1(b) = 1, so its D-weighted swap and external regret are at most 1 = R; printed (with 𝒞 = {D}, β = 0, B = 1, ρ = 0.51) η_Ψ ≈ 0.023, ε ≈ 0.023, while Pr(I_τ = a) = 1/4 > 0 and E[µ_{τ,b} − µ_{τ,a} | I_τ = a] = 1. The proof (p. 17: 'each inequality holds iff the right-hand-side is positive', from Lemma 4.5's hypothesis Δ̃ > 0) supports the repair; with R = 0 the repair gives η = 0 where the printed convention gives +∞
--   - reading: Corollary B.1 does not restate Assumptions 4.1-4.2, the parameters (α, Δ, ρ) or the +∞ convention, and prints ϵ(T) without the agent index → agents satisfy Assumptions 4.1-4.2 with (α, Δ, ρ), α, Δ > 0, as in Theorem 4.2, and the error ε_i is per agent; reason: its proof substitutes into Theorem 4.2 ('Substituting this into the bound of Theorem 4.2', p. 27) and its η's use D^i
--   - reading: a class of distributions 𝒞 → a set of temporal beliefs on [T]; reason: the class is used as weights of C-weighted regret
--   - reading: A implements an IC Bayes ε-Nash equilibrium of the recommendation game (Definitions 3.8-3.9, full arrival beliefs T^i) → for every agent i, every deviation σ' : A → A and every recommendation a with Pr(I_τ = a) > 0, E[µ_{τ,σ'(a)} | I_τ = a] − ε_i ≤ E[µ_{τ,a} | I_τ = a], all expectations at the compliant profile over µ ∼ P_i, rewards ∼ κ_i(µ), the algorithm's randomness and τ ∼ D_i independent; reason: Remark 3.1 (p. 8) and the proof of Theorem 4.1 (p. 17): at σ* the law of the run does not depend on who arrives when, so only (P_i, D_i) matter and agent i's interim payoff is computed this way
--   - generalization: A guarantees expected C-weighted external regret B uniformly for all C ∈ 𝒞 → against every reward sequence in ([0,1]^A)^T fixed in advance, for every C ∈ 𝒞; reason: a weaker hypothesis than a guarantee against adaptive adversaries
--   - encoding: conditional expectations E[· | I_τ = a, σ*_{−i}] for recommendations of nonzero probability → E[(·) 1[I_τ = a]] / Pr(I_τ = a) under the premise 0 < Pr(I_τ = a); reason: definition of conditional expectation on an event of positive probability; the paper's own equation (2)
--   - encoding: Assumption 4.2 for each realization µ in the support of P → P-almost every µ is ρ-slow; reason: the ρ-slow set is closed, so the support condition and the almost-sure condition agree
--   - encoding: given µ, the reward of a on day t is drawn independently each day from a distribution with mean µ_{t,a} → the agent's reward model is a Markov kernel κ sending µ ∈ ([0,1]^A)^T to a product over rounds of laws on [0,1]^A with means µ_t (any such laws); reason: the paper fixes only the means; the kernel quantifies over every choice of laws, measurable in µ so that the expectation over µ ∼ P is defined
--   - encoding: a randomized recommendation algorithm with bandit feedback → behavioural conditionals prob t (past recommendations) (past observed rewards) : a probability vector on A, measurable in the observed rewards; reason: every randomized algorithm induces such conditionals against rewards fixed in advance; measurability makes the expectations over random rewards defined
--   - encoding: a fixed set A of K actions → a finite nonempty type A, K = card A; reason: K = 0 admits no recommendation algorithm; the maxima over a and ϕ need a nonempty A
--   - encoding: gap_{µ,D}(a) = min_{b≠a} E_D[µ_{t,a} − µ_{t,b}] (an empty minimum when K = 1) → Finset.inf over b ≠ a in WithTop ℝ, which is +∞ when a is the only action; reason: the empty minimum is read as +∞; for K = 1 Assumption 4.1 then reads α ≤ 1 and the conclusion is trivial (σ'(a) = a), and no instance with K ≥ 2 changes
--   - encoding: rounds t ∈ [T] = {1, …, T} → rounds t : Fin T = {0, …, T−1}; reason: index shift; only differences |t − s| and the order enter
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Corollary B.1, p. 27 (PDF 27)

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_c4.hex_76.Def_PriorAgnosticIC_IsRewardModel
import Definitions.hex_98.hex_09.Def_PriorAgnosticIC_ExtRegretGuarantee
import Definitions.hex_d8.hex_4d.Def_PriorAgnosticIC_IsApproxICAgent
import Definitions.hex_62.hex_2c.Def_PriorAgnosticIC_Assumption41
import Definitions.hex_4d.hex_89.Def_PriorAgnosticIC_etaVal
import Definitions.hex_b4.hex_a2.Def_PriorAgnosticIC_dTV

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace PriorAgnosticIC

/-- **Corollary B.1, with the corrected `+∞` convention.** Let `T` agents have beliefs
`(P i, κ i, D i)` satisfying Assumptions 4.1 and 4.2 with `(α, Δ, ρ)`, `α, Δ > 0`, as in
Theorem 4.2. Let `𝒞` be a class of temporal beliefs, `β ≥ 0`, and suppose every `D i` is within
total variation distance `β` of some `C^i ∈ conv(𝒞)`. If `alg` guarantees expected `C`-weighted
external regret `B` for every `C ∈ 𝒞`, then compliance is an incentive-compatible Bayes `ε`-Nash
equilibrium with error for agent `i` `ε_i = min{η_Ψ, η_Φ, 1}`, where, with
`c_i = 2√(2W_2(D_i) ln 2K)`,
`η_Ψ = (B + 2β + 2ρΦ(D_i) + c_i)(Δ − 2ρΨ_max(D_i)) / (α(Δ − 2ρΨ_max(D_i) − B − 2β − c_i))`,
`η_Φ = Δ(B + 2β + 2ρΦ(D_i) + c_i) / (α(Δ − 2ρΦ(D_i) − B − 2β − c_i))` (Theorem 4.2's error term
with `R = B + 2β`), each `η` read as `+∞` unless its denominator is positive.

arXiv:2602.20465v1, Corollary B.1, p. 27 (PDF 27). -/
theorem corollary_B_1 {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (α Δ ρ : ℝ) (hα : 0 < α) (hΔ : 0 < Δ)
    (P : Fin T → Measure (Fin T → A → ℝ)) (κ : Fin T → Kernel (Fin T → A → ℝ) (Fin T → A → ℝ))
    (D : Fin T → Fin T → ℝ)
    (hP : ∀ i, IsRewardBelief (P i)) (hκ : ∀ i, IsRewardModel (κ i))
    (hD : ∀ i, IsTemporalBelief (D i))
    (h41 : ∀ i, Assumption41 (P i) (D i) α Δ) (h42 : ∀ i, Assumption42 (P i) ρ)
    (alg : BanditAlg A) (𝒞 : Set (Fin T → ℝ)) (h𝒞 : ∀ C ∈ 𝒞, IsTemporalBelief C)
    (B β : ℝ) (hβ : 0 ≤ β) (hclose : ∀ i, ∃ C ∈ convexHull ℝ 𝒞, dTV (D i) C ≤ β)
    (hB : ∀ C ∈ 𝒞, ExtRegretGuarantee alg C B) :
    ∀ i : Fin T, IsApproxICAgent alg (P i) (κ i) (D i)
      (epsExt (Fintype.card A) α Δ ρ (D i) (B + 2 * β)) := by sorry

end PriorAgnosticIC
