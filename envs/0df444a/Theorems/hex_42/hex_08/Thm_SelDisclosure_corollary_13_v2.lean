-- Prove2me | Theorems.hex_42.hex_08.Thm_SelDisclosure_corollary_13_v2
-- name    : SelDisclosure.corollary_13_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T17:36:58.257169+00:00
-- url     : https://prove2.me/theorems/4208efee-02b9-566d-beb9-60242893a59b
-- title:
--   Corollary 13 — J(J−1)/2 + 1 outcomes suffice, and two under MLRP
-- statement:
--   **Corollary 13.** The minimal optimal experiment tracks at most $J(J-1)/2+1$ outcomes: every experiment $\mathcal E^*$ can be merged into one with at most $J(J-1)/2+1$ outcomes without changing the imitation equilibrium outcome. Furthermore, if $\mathcal D^*$ satisfies MLRP with respect to $\{f^*_j\}$, then a binary outcome space suffices.
--
--   **Standing assumptions and equilibrium notion.** The game is *regular* (`Regular`): every state has positive prior probability, distinct states have distinct distributions ($f_j\ne f_k$ for $j\ne k$), and the data-mass density is positive on $(0,1)$. An *imitation equilibrium* is a perfect Bayesian equilibrium that satisfies Definition 2.1(a) for every type and Definition 2.1(b) for every type holding a positive mass of data, $\mu\in(0,1]$ (`IsImitationEq_v2`).
--
--   Differences from the source:
--   - reading: the minimal optimal experiment tracks at most J(J−1)/2 + 1 outcomes → there is a merge π : 𝒟* → Fin n with n ≤ J(J−1)/2 + 1 such that every otherwise identical main-text game with the merged experiment has the same imitation equilibrium outcome; reason: the count is for an experiment keeping one maximizer of f*_k/f*_j per pair j < k plus one merged outcome; with ties S* itself can exceed J(J−1)/2 outcomes (map note on cor-13), and by Proposition 2 only the r_j(k) matter
--   - encoding: 𝒟* satisfies MLRP → for some linear order on 𝒟*, `MLRP` holds; reason: the source fixes an ordering of 𝒟* for MLRP
--   - encoding: outcome û_j(μ) = u_σ(μ f_j) for μ f_j ∈ 𝒯 (types as datasets) → `uhat G β j μ` for `μ ∈ [0,1]` and every state index `j`; reason: types are encoded as pairs (μ, j), since distinct states can share a dataset
--   - correction: standing assumptions left implicit in the source (every state has positive prior probability; distinct states have distinct $f_j$, 'any nonzero measure of data fully informs the sender of the state'; $g$ 'supported on $[0,1]$') → the hypothesis `Regular`: $\beta_0(\theta_j)>0$ for all $j$, $f$ injective, $g_j>0$ on $(0,1)$; reason: with a zero-probability state, or a range of data masses of density zero, Bayes' rule leaves the beliefs at the corresponding datasets free and the imitation equilibrium outcome is not unique; with $f_j=f_k$ two states share their datasets and a type cannot 'play a message other than its own dataset' by imitating the other state; excluded cases: priors without full support, $f_j=f_k$ for some $j\ne k$, densities vanishing inside $(0,1)$
--   - correction: Definition 2.1(b) for every type $\mu f_j$, $\mu\in[0,1]$ → for every type with $\mu\in(0,1]$ (`IsImitationEq_v2`), and the outcome $\hat u_j(\mu)$ is asserted for $\mu\in(0,1]$; reason: the type with no data can only send the empty message, so it cannot play a message other than its own dataset; clause (b) at $\mu=0$ forces the posterior mean at the empty message down to $\theta_1$, hence $\hat u_j(0)=\theta_1$ for all $j$, which contradicts continuity of $\hat u_j$ at $0$ whenever types with little data earn more than $\theta_1$; without it, $\hat u_j(0)$ is the posterior mean at the empty message, which is off path and not determined by the equilibrium; excluded cases: $\mu=0$ (a set of types of prior mass zero)
--
--   **Formalization Note.** This statement supersedes `SelDisclosure.corollary_13`, which was disproved as formalized (the counterexample uses a prior that gives a state probability zero, where Bayes' rule leaves beliefs free). The definitions `Regular`, `IsImitationEq_v2` and `frontier_v2` are in `Def_SelDisclosure_IsImitationEq_v2`; all other definitions are unchanged.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Corollary 13, p. 22 (PDF 23)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
import Definitions.hex_42.hex_49.Def_SelDisclosure_Splinters

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Corollary 13** (Gao, arXiv:2204.07191v3, Corollary 13, p. 22 (PDF 23)). The minimal
optimal experiment tracks at most `J(J−1)/2 + 1` outcomes: for every experiment
`E* = (𝒟*, {f*_j})` there is a merge `π : 𝒟* → Fin n` of its outcomes with
`n ≤ J(J−1)/2 + 1` that leaves the imitation equilibrium outcome unchanged (in every otherwise
identical main-text game). Furthermore, if `𝒟*` satisfies MLRP with respect to `{f*_j}` for a
linear order on `𝒟*`, a binary outcome space suffices: some merge with `n ≤ 2` leaves the
outcome unchanged.

Formalization note: the count is for an experiment that keeps one maximizer of
`f*_k/f*_j` per pair `j < k` (by Proposition 2 only the `r_j(k)` matter); with ties `S*`
itself can exceed `J(J−1)/2` outcomes.

**Formalization Note (v2).** The game is assumed regular (`Regular`: positive prior on every
state, pairwise distinct `f_j`, `g_j > 0` on `(0,1)`), the equilibrium notion is
`IsImitationEq_v2` (Definition 2.1(b) only for types with `μ ∈ (0,1]`), and outcomes are asserted
for `μ ∈ (0,1]`: the value `û_j(0)` is the posterior mean at the empty message, which an
equilibrium does not determine. Supersedes `corollary_13`. -/
theorem corollary_13_v2 {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D)
    (hG : MainTextData G) (hreg : Regular G) :
    (∃ (n : ℕ) (π : D → Fin n), n ≤ J * (J - 1) / 2 + 1 ∧
      ∀ G' : Game J (Fin n), G'.θ = G.θ → G'.prior = G.prior → G'.g = G.g →
        (∀ j i, G'.f j i = ∑ d ∈ Finset.univ.filter (fun d => π d = i), G.f j d) →
        ∀ (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ)
          (σ' : Kernel (ℝ × Fin J) (Fin n → ℝ)) (β' : (Fin n → ℝ) → Fin J → ℝ),
          IsImitationEq_v2 G σ β → IsImitationEq_v2 G' σ' β' →
            ∀ j : Fin J, ∀ μ ∈ Set.Ioc (0 : ℝ) 1, uhat G β j μ = uhat G' β' j μ) ∧
    ∀ ord : LinearOrder D, @MLRP J D ord G.f →
      ∃ (n : ℕ) (π : D → Fin n), n ≤ 2 ∧
        ∀ G' : Game J (Fin n), G'.θ = G.θ → G'.prior = G.prior → G'.g = G.g →
          (∀ j i, G'.f j i = ∑ d ∈ Finset.univ.filter (fun d => π d = i), G.f j d) →
          ∀ (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ)
            (σ' : Kernel (ℝ × Fin J) (Fin n → ℝ)) (β' : (Fin n → ℝ) → Fin J → ℝ),
            IsImitationEq_v2 G σ β → IsImitationEq_v2 G' σ' β' →
              ∀ j : Fin J, ∀ μ ∈ Set.Ioc (0 : ℝ) 1, uhat G β j μ = uhat G' β' j μ := by sorry

end SelDisclosure
