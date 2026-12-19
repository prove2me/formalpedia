-- Prove2me | Theorems.hex_08.hex_36.Thm_SelDisclosure_theorem_14_v2
-- name    : SelDisclosure.theorem_14_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:34:52.477821+00:00
-- url     : https://prove2.me/theorems/0836e270-5b1e-57f0-b379-702d654be5da
-- title:
--   Theorem 14 — truth-leaning outcomes of finite-data games converge to the imitation outcome
-- statement:
--   **Theorem 14.** Let $\mathcal G$ be the continuum game (main-text assumptions) and $\mathcal G_N$, $N\ge1$, the finite-data games with the same states, prior, outcome set and distributions $f_j$, in which the number of observations has law $G_N$ on $\{0,\dots,N\}$ with $G_N(n)>0$ for every $n\le N$. If $\mathcal G$ is the limit game for $\mathcal G_1,\mathcal G_2,\dots$ (Definition 6.1), then the truth-leaning equilibrium outcomes of $\mathcal G_1,\mathcal G_2,\dots$ converge to the imitation equilibrium outcome of $\mathcal G$ (Definition 6.2): for every choice of truth-leaning equilibria $(\sigma_N,\beta_N)$ of $\mathcal G_N$ and every imitation equilibrium of $\mathcal G$, the extended outcomes $u_{\sigma_N}(t)$ (best posterior mean over the messages of $\mathcal G_N$ contained in $t$) converge to $u_{\sigma^*}(t)$ uniformly over the types $t=\mu f_j$ with $\mu\in[a,1]$, for every $a>0$.
--
--   **Standing assumptions and equilibrium notion.** The game is *regular* (`Regular`): every state has positive prior probability, distinct states have distinct distributions ($f_j\ne f_k$ for $j\ne k$), and the data-mass density is positive on $(0,1)$. An *imitation equilibrium* is a perfect Bayesian equilibrium that satisfies Definition 2.1(a) for every type and Definition 2.1(b) for every type holding a positive mass of data, $\mu\in(0,1]$ (`IsImitationEq_v2`).
--
--   Differences from the source:
--   - reading: Definition 6.1: N G_N(n/N) →_unif G(μ) → uniform convergence of the CDF of n/N to G at the grid points: sup_{j, n ≤ N} |P_{G_N}(n' ≤ n) − G_j(n/N)| → 0; reason: the printed formula is garbled (it mixes the CDF G with a factor N); Appendix E (PDF 48) uses sup_{n,j} |G^j_N(n) − G_j(n)| → 0; the density reading implies this one
--   - reading: truth-leaning equilibrium of 𝒢_N (Section 2.1, after Hart et al. 2017) → an equilibrium of 𝒢_N that is the pointwise limit of equilibria (strategies and beliefs) of perturbed games with ε_t > 0, ε_{t|t} ∈ (0,1), ε → 0; reason: Section 2.1 defines it as the limit of equilibria of ε-perturbed games; the game is finite, so all modes of convergence agree
--   - encoding: the truth-leaning equilibrium outcomes converge to the imitation equilibrium outcome → for every sequence of truth-leaning equilibria (N ≥ 1) and every imitation equilibrium, TendstoUniformlyOn over {(μ, j) : μ ∈ [0,1]} of the extended outcomes; reason: Definition 6.2 (uniform convergence over types in 𝒯); truth-leaning outcomes of 𝒢_N and imitation outcomes of 𝒢 are unique, so quantifying over all of them adds no case
--   - encoding: outcome u_σ(t) = payoff of the best feasible message (max) → `outcomeAt`: supremum of E_{β(·|m)}[θ] over feasible m; reason: equal whenever the maximum exists, which sender optimality guarantees for every type
--   - correction: standing assumptions left implicit in the source (every state has positive prior probability; distinct states have distinct $f_j$, 'any nonzero measure of data fully informs the sender of the state'; $g$ 'supported on $[0,1]$') → the hypothesis `Regular`: $\beta_0(\theta_j)>0$ for all $j$, $f$ injective, $g_j>0$ on $(0,1)$; reason: with a zero-probability state, or a range of data masses of density zero, Bayes' rule leaves the beliefs at the corresponding datasets free and the imitation equilibrium outcome is not unique; with $f_j=f_k$ two states share their datasets and a type cannot 'play a message other than its own dataset' by imitating the other state; excluded cases: priors without full support, $f_j=f_k$ for some $j\ne k$, densities vanishing inside $(0,1)$
--   - correction: Definition 2.1(b) for every type $\mu f_j$, $\mu\in[0,1]$ → for every type with $\mu\in(0,1]$ (`IsImitationEq_v2`); reason: the type with no data can only send the empty message, so it cannot play a message other than its own dataset, and clause (b) at $\mu=0$ would force $\hat u_j(0)=\theta_1$ for all $j$; excluded cases: none (the types with $\mu=0$ have prior mass zero)
--   - correction: uniform convergence over all types $t\in\mathcal T$ → uniform convergence over the types with $\mu\in[a,1]$, for every $a>0$; reason: the limit outcome at $\mu=0$ is the posterior mean at the empty message, which the imitation equilibrium does not determine; and near $\mu=0$ uniformity can fail: if state $\theta_J$ has an outcome that no other state produces then $\hat u_J(\mu)=\theta_J$ for every $\mu>0$, while in $\mathcal G_N$ a dataset $\mu f_J$ with $\mu<1/N$ contains no message of $\mathcal G_N$ other than the empty one; excluded cases: uniformity on a neighbourhood of $\mu=0$
--   - correction: $G_N$ any distribution of the number of observations on $\{0,\dots,N\}$ → $G_N(n)>0$ for every $n\le N$ (`hGNpos`); reason: a count vector whose total has probability zero is a type of prior mass zero, and if every type that can send a message has prior mass zero then neither Bayes' rule nor the truth-leaning refinement constrains the belief at that message; e.g. if $G_N(n)=0$ for $n>N-\sqrt N$ the beliefs at the largest messages can be set to $\theta_J$, so that $u_{\sigma_N}(f_j)=\theta_J$ for every $j$ and the convergence fails at $\mu=1$; excluded cases: laws $G_N$ without full support on $\{0,\dots,N\}$
--
--   **Formalization Note.** This statement supersedes `SelDisclosure.theorem_14`, which was disproved as formalized (the counterexample uses a prior that gives a state probability zero, where Bayes' rule leaves beliefs free). The definitions `Regular`, `IsImitationEq_v2` and `frontier_v2` are in `Def_SelDisclosure_IsImitationEq_v2`; all other definitions are unchanged.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Theorem 14 with Definitions 6.1–6.2, pp. 24–25 (PDF 25–26)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
import Definitions.hex_9e.hex_6a.Def_SelDisclosure_IsTruthLeaning
import Definitions.hex_64.hex_54.Def_SelDisclosure_IsLimitGame

open MeasureTheory ProbabilityTheory Filter

namespace SelDisclosure

/-- **Theorem 14** (Gao, arXiv:2204.07191v3, Theorem 14, p. 25 (PDF 26), with Definitions 6.1
and 6.2). Let `G` be the continuum game (main-text assumptions) and let `𝒢_N`, `N ≥ 1`, be the
finite-data games with the same states, prior, outcomes and `f_j`, where the number of
observations has law `GN N` on `{0, …, N}`. If `G` is the limit game of the `𝒢_N`, then for
every choice of truth-leaning equilibria `(σ_N, β_N)` of `𝒢_N` and every imitation equilibrium
`(σ*, β*)` of `G`, the extended outcomes `u_{σ_N}(t)` converge to `u_{σ*}(t)` uniformly over the
types `t = μ f_j ∈ 𝒯`.

**Formalization Note (v2).** The game is assumed regular (`Regular`), the continuum equilibrium
notion is `IsImitationEq_v2`, and the convergence is uniform over the types with `μ ∈ [a, 1]`, for
every `a > 0`. Every number of observations `n ≤ N` has positive probability under `G_N`
(`hGNpos`). Supersedes `theorem_14`. -/
theorem theorem_14_v2 {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D)
    (hG : MainTextData G) (hreg : Regular G) (GN : ℕ → ℕ → ℝ)
    (hGN : ∀ N, 1 ≤ N → IsDataCountLaw N (GN N))
    (hGNpos : ∀ N, 1 ≤ N → ∀ n ≤ N, 0 < GN N n)
    (hlim : IsLimitGame G GN)
    (σN : ℕ → (D → ℕ) → (D → ℕ) → ℝ) (βN : ℕ → (D → ℕ) → Fin J → ℝ)
    (hTL : ∀ N, 1 ≤ N → IsTruthLeaning G N (GN N) (σN N) (βN N))
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β) :
    ∀ a : ℝ, 0 < a → TendstoUniformlyOn (fun N (t : ℝ × Fin J) => finOutcome G N (βN N) (dataset G t))
      (fun t => outcomeAt G β (dataset G t)) atTop {t | t.1 ∈ Set.Icc a 1} := by sorry

end SelDisclosure
