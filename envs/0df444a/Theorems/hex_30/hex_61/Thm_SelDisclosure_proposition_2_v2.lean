-- Prove2me | Theorems.hex_30.hex_61.Thm_SelDisclosure_proposition_2_v2
-- name    : SelDisclosure.proposition_2_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:33:46.597657+00:00
-- url     : https://prove2.me/theorems/3061ae7f-3882-5751-bb4f-e0fb8eb6a6c0
-- title:
--   Proposition 2 — sufficiency of the distinguishability factors r_j(k)
-- statement:
--   **Proposition 2 (Sufficiency).** Two main-text games $\mathcal G$ and $\mathcal G'$ that share the state space $\Theta$, the prior $\beta_0$ and the data-mass distribution $G$, possibly with different outcome sets $\mathcal D,\mathcal D'$ and generating distributions $\{f_j\},\{f'_j\}$, yield the same imitation equilibrium outcome if $r_j(k)=\max_d f_k(d)/f_j(d)$ equals $r'_j(k)=\max_{d'}f'_k(d')/f'_j(d')$ for all $j,k$: $\hat u_j(\mu)=\hat u'_j(\mu)$ for all $\mu\in(0,1]$ and all $j$.
--
--   **Standing assumptions and equilibrium notion.** The game is *regular* (`Regular`): every state has positive prior probability, distinct states have distinct distributions ($f_j\ne f_k$ for $j\ne k$), and the data-mass density is positive on $(0,1)$. An *imitation equilibrium* is a perfect Bayesian equilibrium that satisfies Definition 2.1(a) for every type and Definition 2.1(b) for every type holding a positive mass of data, $\mu\in(0,1]$ (`IsImitationEq_v2`).
--
--   Differences from the source:
--   - reading: the two games must yield the same outcome → their imitation equilibrium outcomes coincide as functions of the type (μ, j); reason: the proposition is stated for the imitation equilibrium characterized in Section 3 (PDF 14–15); outcomes of other PBE are not unique (PDF 7–8); datasets of the two games live in different spaces, so outcomes are compared on (μ, j)
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq_v2`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
--   - correction: standing assumptions left implicit in the source (every state has positive prior probability; distinct states have distinct $f_j$, 'any nonzero measure of data fully informs the sender of the state'; $g$ 'supported on $[0,1]$') → the hypothesis `Regular`: $\beta_0(\theta_j)>0$ for all $j$, $f$ injective, $g_j>0$ on $(0,1)$; reason: with a zero-probability state, or a range of data masses of density zero, Bayes' rule leaves the beliefs at the corresponding datasets free and the imitation equilibrium outcome is not unique; with $f_j=f_k$ two states share their datasets and a type cannot 'play a message other than its own dataset' by imitating the other state; excluded cases: priors without full support, $f_j=f_k$ for some $j\ne k$, densities vanishing inside $(0,1)$
--   - correction: Definition 2.1(b) for every type $\mu f_j$, $\mu\in[0,1]$ → for every type with $\mu\in(0,1]$ (`IsImitationEq_v2`), and the outcome $\hat u_j(\mu)$ is asserted for $\mu\in(0,1]$; reason: the type with no data can only send the empty message, so it cannot play a message other than its own dataset; clause (b) at $\mu=0$ forces the posterior mean at the empty message down to $\theta_1$, hence $\hat u_j(0)=\theta_1$ for all $j$, which contradicts continuity of $\hat u_j$ at $0$ whenever types with little data earn more than $\theta_1$; without it, $\hat u_j(0)$ is the posterior mean at the empty message, which is off path and not determined by the equilibrium; excluded cases: $\mu=0$ (a set of types of prior mass zero)
--
--   **Formalization Note.** This statement supersedes `SelDisclosure.proposition_2`, which was disproved as formalized (the counterexample uses a prior that gives a state probability zero, where Bayes' rule leaves beliefs free). The definitions `Regular`, `IsImitationEq_v2` and `frontier_v2` are in `Def_SelDisclosure_IsImitationEq_v2`; all other definitions are unchanged.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Proposition 2, p. 13 (PDF 14)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
import Definitions.hex_dd.hex_8a.Def_SelDisclosure_distFactor

open MeasureTheory ProbabilityTheory

namespace SelDisclosure

/-- **Proposition 2** (Sufficiency; Gao, arXiv:2204.07191v3, Proposition 2, p. 13 (PDF 14)).
Two disclosure games `G = 𝒢(Θ, 𝒟, β₀, {f_j}, G)` and `G' = 𝒢(Θ, 𝒟', β₀, {f'_j}, G)` with the
same states, prior and data-mass distribution, possibly different outcome sets and generating
distributions, but the same distinguishability factors `r_j(k) = r'_j(k)` for all `j, k`, have
the same imitation equilibrium outcome: `û_j(μ) = û'_j(μ)` for all `μ ∈ [0,1]` and all `j`.

**Formalization Note (v2).** The game is assumed regular (`Regular`: positive prior on every
state, pairwise distinct `f_j`, `g_j > 0` on `(0,1)`), the equilibrium notion is
`IsImitationEq_v2` (Definition 2.1(b) only for types with `μ ∈ (0,1]`), and outcomes are asserted
for `μ ∈ (0,1]`: the value `û_j(0)` is the posterior mean at the empty message, which an
equilibrium does not determine. Regularity of `G'` follows from that of `G` (same prior and
density; `r_j(k) = 1` iff `f_j = f_k`). Supersedes `proposition_2`. -/
theorem proposition_2_v2 {J : ℕ} {D D' : Type*} [Fintype D] [Fintype D'] (G : Game J D)
    (G' : Game J D') (hG : MainTextData G) (hreg : Regular G)
    (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior) (hg : G'.g = G.g)
    (hr : ∀ j k, distFactor G.f j k = distFactor G'.f j k)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β)
    (σ' : Kernel (ℝ × Fin J) (D' → ℝ)) (β' : (D' → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq_v2 G' σ' β') :
    ∀ j : Fin J, ∀ μ ∈ Set.Ioc (0 : ℝ) 1, uhat G β j μ = uhat G' β' j μ := by sorry

end SelDisclosure
