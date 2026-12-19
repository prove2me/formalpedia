-- Prove2me | Theorems.hex_1d.hex_4e.Thm_ReputationExit_theorem_1_v2
-- name    : ReputationExit.theorem_1_v2
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:27:33.926031+00:00
-- url     : https://prove2.me/theorems/1d4eb8f7-9a23-5a24-a02f-e7308f79c37b
-- title:
--   Theorem 1 (Markov Commitment) — on-path commitment, Stackelberg payoff, and converse
-- statement:
--   Assume the standing assumptions (with every short-run action set $A_i$ non-empty), Assumption 1, that $c^*$ is a lower Stackelberg action and that $N(\beta c^*)$ is connected. (Forward) If strict $c^*$ incentive compatibility holds, then for every prior $\mu_0(\omega_R)=p\in(0,1)$: Markov perfect equilibria exist; in every one, the rational long-run player plays $c^*$ at every history of positive probability under the rational type's law $P_\sigma$; and $\underline U^M=V_*$. (Converse) If the primitives are monotone, $N(0)$ is single-valued and weak $c^*$ incentive compatibility fails, then $\limsup_{\mu_0(\omega_R)\to1}|\underline U^M-V_*|>0$: there is $\varepsilon>0$ such that for priors arbitrarily close to $1$ either no Markov perfect equilibrium exists or $|\underline U^M-V_*|\ge\varepsilon$.
--
--   Differences from the source:
--   - reading: sigma_L(h^t) for h^t in supp(P_sigma) (bars lost in the text layer) → the rational type's stage strategy at histories of positive probability under the rational type's law; reason: p. 9 defines P_sigma as the law when omega = omega_R; the committed type plays c* by definition
--   - encoding: limsup |U^M - V_*| > 0 as mu_0(omega_R) -> 1 → exists eps > 0, frequently as p -> 1-: no MPE, or |U^M - V_*| >= eps; reason: avoids the real limsup default on unbounded or empty sets; an empty MPE set is inf = +infinity, a positive gap
--   - encoding: payoff extrema U, Ubar, U^M, Ubar^M (inf/sup of equilibrium payoffs) → sInf/sSup of the computed equilibrium payoff set, with nonemptiness asserted where a value is claimed; reason: payoffs lie in [0, B(1-xi)/xi] under the standing assumptions, so the extrema are honest once the set is nonempty
--   - reading: public randomization device (p. 8) → not modeled; histories are (y_s, c_s)_{s<t} as printed; reason: Definition 1, footnote 13 and every statement use these histories; the equilibria constructed in the proofs (pp. 27-34) use continuation values attained by pure stationary profiles
--   - reading: consistency: (sigma^n, mu^n) -> (sigma, mu), sigma^n in the strong topology of Luo (2025), supp(P^sigma^n) = H → fully supported trembles of the rational type converging history-wise in action probabilities, with action-record Bayes posteriors converging history-wise to mu; reason: Luo (2025) is not available; on countable C pointwise convergence of masses is total-variation convergence at each history; footnote 9 reads histories as long-run action records, and signal likelihoods cancel in Bayes rule because both types face the same short-run play
--   - encoding: each short-run player $i$ chooses $a_i$ from a compact metrizable set $A_i$ (§2.1, p. 7) → every $A_i$ is assumed non-empty; reason: a player with no action is not a player, and with an empty $A_i$ there is no mixed profile and no strategy profile at all, so the Nash correspondence and every equilibrium payoff set are empty while all hypotheses on the primitives hold vacuously
--
--   **Formalization Note.** This statement supersedes `ReputationExit.theorem_1`, which did not require the short-run action sets to be non-empty and was disproved by the degenerate game with one short-run player and $A_0=\emptyset$. Nothing else is changed.
-- source:
--   arXiv:2404.18884v8, Theorem 1, pp. 14-15

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false

namespace ReputationExit

open Filter Set Topology

/-- Luo, arXiv:2404.18884v8, Theorem 1 (Markov Commitment), pp. 14--15.

Every short-run action set `Aᵢ` is non-empty (`[∀ i, Nonempty (A i)]`), as in the source, where each short-run
player chooses an action from the compact metrizable set `Aᵢ`. This hypothesis is what distinguishes
this statement from the superseded `ReputationExit.theorem_1`. -/
theorem theorem_1_v2 {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hcstar : G.toEnv.IsLowerStackelbergAction 1 cstar) (hconn : G.ConnectedNash cstar) :
    (G.toEnv.StrictIC 1 cstar → ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      (G.toEnv.markovPayoffs cstar 1 p).Nonempty ∧
      (∀ σ μ, G.toEnv.IsMarkovPerfect cstar 1 p σ μ →
        ∀ h, 0 < G.toEnv.histProb σ.long σ.short h → σ.long h = PMF.pure cstar) ∧
      G.toEnv.lowerMarkov cstar 1 p = G.toEnv.lowerStackelberg 1) ∧
    (G.Monotone → G.NashZeroSingleValued → ¬ G.toEnv.WeakIC 1 cstar →
      ∃ ε > 0, ∃ᶠ p in 𝓝[<] (1 : ℝ),
        G.toEnv.markovPayoffs cstar 1 p = ∅ ∨
          ε ≤ |G.toEnv.lowerMarkov cstar 1 p - G.toEnv.lowerStackelberg 1|) := by sorry

end ReputationExit
