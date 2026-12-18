-- Prove2me | Theorems.hex_41.hex_1a.Thm_ReputationExit_proposition_3
-- name    : ReputationExit.proposition_3
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:35.569171+00:00
-- url     : https://prove2.me/theorems/411a9697-fdc4-5c04-9681-3b01abae8a50
-- title:
--   Proposition 3 (Anti-Commitment; corrected: positive worst-case payoff at ĉ)
-- statement:
--   Fix $(C,u,v,\rho)$ satisfying the standing assumptions, with (1) $\{0\}=\arg\max_{c\in C}v(a,c)$ for every $a$, (2) for some $\hat c$, $\overline{\bigcup_{\alpha\in N(0)}\operatorname{supp}\alpha}\cap\overline{\bigcup_{\alpha\in N(\hat c)}\operatorname{supp}\alpha}=\emptyset$, and (correction) $\inf_{\alpha\in N(\hat c)}v(\alpha,\hat c)>0$. Then for all $M,\varepsilon>0$ there are $\xi>0$, a survival function $f$ (continuous, values in $(0,1-\xi]$) and a lower Stackelberg action $c^*$ of the resulting game such that Assumptions 1 and 2 hold and (1) $\bar U\ge V_*\ge M$ at every prior $\mu_0(\omega_R)\in(0,1)$ (with sequential equilibria existing), and (2) $\limsup_{\mu_0(\omega_R)\to1}\underline U\le\varepsilon$: for every $\varepsilon'>\varepsilon$, for all priors close enough to $1$, sequential equilibria exist and $\underline U<\varepsilon'$.
--
--   Differences from the source:
--   - correction: hypotheses (1)-(2) with weakly positive payoffs → adds 0 < inf_{alpha in N(c-hat)} v(alpha, c-hat); reason: v(., c-hat) = 0 satisfies (1)-(2) but every admissible f then has V_* bounded by the zero payoff at c-hat or fails strict IC at c* = 0, so V_* >= M fails (DISPROOF.md); the proof on p. 28 sets v^{c-hat} = min_{N(c-hat)} v(alpha, c-hat) and needs (1-xi) v^{c-hat}/xi > M; excluded cases: primitives whose worst Nash payoff at c-hat is zero
--   - reading: U-bar >= V_* (prior unspecified) → at every prior in (0,1); reason: the proof (pp. 13-14, 28-29) builds the pooling equilibrium for every prior
--   - reading: "f satisfying Assumptions 1 and 2" → f satisfies the standing survival assumptions for the exhibited xi, Assumption 1, and strict IC for a lower Stackelberg action c* of the new game; reason: c* is defined as a maximizer in V_* (p. 9) and Assumption 2 is stated for it
--   - encoding: limsup_{mu_0(omega_R) -> 1} U <= eps → for every eps' > eps, eventually as p -> 1-: SE exist and U < eps'; reason: equivalent for bounded payoffs and free of the real limsup default
--   - encoding: payoff extrema U, Ubar, U^M, Ubar^M (inf/sup of equilibrium payoffs) → sInf/sSup of the computed equilibrium payoff set, with nonemptiness asserted where a value is claimed; reason: payoffs lie in [0, B(1-xi)/xi] under the standing assumptions, so the extrema are honest once the set is nonempty
--   - reading: public randomization device (p. 8) → not modeled; histories are (y_s, c_s)_{s<t} as printed; reason: Definition 1, footnote 13 and every statement use these histories; the equilibria constructed in the proofs (pp. 27-34) use continuation values attained by pure stationary profiles
--   - reading: consistency: (sigma^n, mu^n) -> (sigma, mu), sigma^n in the strong topology of Luo (2025), supp(P^sigma^n) = H → fully supported trembles of the rational type converging history-wise in action probabilities, with action-record Bayes posteriors converging history-wise to mu; reason: Luo (2025) is not available; on countable C pointwise convergence of masses is total-variation convergence at each history; footnote 9 reads histories as long-run action records, and signal likelihoods cancel in Bayes rule because both types face the same short-run play
--   - generalization: the standing connectedness of N(beta c*) (p. 7) → not assumed; reason: connectedness depends only on u, and the constructions (pp. 13-14, 28-29) use only Proposition 1 and explicit profiles; the Lean claim specializes to the printed one
-- source:
--   arXiv:2404.18884v8, Proposition 3, pp. 12-13; proof p. 28

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false

namespace ReputationExit

open Filter Set Topology

/-- Luo, arXiv:2404.18884v8, Proposition 3 (Anti-Commitment), pp. 12--13, with the positive
worst-case payoff at `ĉ` that the construction on p. 28 requires (`v^ĉ > 0`). -/
theorem proposition_3 {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hUV : G.StandingUV) (hρ : ∀ a, ∀ c ∈ G.C, ∑ y, G.ρ a c y = 1)
    (hdom : ∀ a, {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} = {0})
    (chat : G.toEnv.C)
    (hsep : closure (⋃ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), (profileMeasure α).support) ∩
      closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support) = ∅)
    (hpos : 0 < sInf ((fun α => StageGame.expect α (fun a => G.v a chat)) ''
      G.toEnv.resp (PMF.pure chat))) :
    ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ f' : (∀ i, A i) → ℝ → ℝ, ∃ cstar : G.toEnv.C,
        let G' : StageGame n A Y := { G with f := f' }
        G'.StandingF ξ ∧ G'.Assumption1 ∧
        G'.toEnv.IsLowerStackelbergAction 1 cstar ∧ G'.toEnv.StrictIC 1 cstar ∧
        -- (1) \bar U ≥ V_* ≥ M
        (∀ p ∈ Set.Ioo (0 : ℝ) 1, (G'.toEnv.seqPayoffs cstar 1 p).Nonempty ∧
          G'.toEnv.lowerStackelberg 1 ≤ G'.toEnv.upperSeq cstar 1 p) ∧
        M ≤ G'.toEnv.lowerStackelberg 1 ∧
        -- (2) limsup_{μ₀(ω_R) → 1} \underline U ≤ ε
        ∀ ε' > ε, ∀ᶠ p in 𝓝[<] (1 : ℝ),
          (G'.toEnv.seqPayoffs cstar 1 p).Nonempty ∧ G'.toEnv.lowerSeq cstar 1 p < ε' := by sorry

end ReputationExit
