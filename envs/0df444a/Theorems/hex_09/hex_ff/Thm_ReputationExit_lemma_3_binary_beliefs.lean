-- Prove2me | Theorems.hex_09.hex_ff.Thm_ReputationExit_lemma_3_binary_beliefs
-- name    : ReputationExit.lemma_3_binary_beliefs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:13:05.042696+00:00
-- url     : https://prove2.me/theorems/09ff3c58-e785-5e3a-a6e0-06c182fc56b8
-- title:
--   Lemma 3 proof: in Markov equilibria short-run players face $\beta_t c^*$ with $\beta_t=\mu_t(\omega_{c^*})+\mu_t(\omega_R)\sigma_t(c^*)$
-- statement:
--   This is the belief computation at the end of the **proof of Lemma 3** of Luo, *Reputation in the Shadow of Exit* (Appendix, p. 32): at clean histories the short-run players face
--   $$\beta_t=\mu_t(\omega_{c^*})+\mu_t(\omega_R)\,\sigma_t(c^*),$$
--   and their stage play lies in $N(\beta_tc^*)$. Combined with Lemma 2 this holds at every history of a Markov perfect equilibrium.
--
--   Let $G$ be a stage game satisfying the standing assumptions and Assumption 1. Consider the game with types $\{\omega_R,\omega_{c^*}\}$, where $c^*\neq0$ and the prior probability $p$ of the rational type is positive. Let $(\sigma,\mu)$ be a Markov perfect equilibrium without discounting, and write $\mu(h)$ for the belief at history $h$ that the long-run player is rational. Then at every history $h$, with $a(h)=\sigma_L(h)(0)$ the probability that the rational type plays $0$:
--
--   1. the rational type mixes only between $0$ and $c^*$, so that $\sigma_L(h)(c^*)=1-a(h)$;
--   2. the short-run players' predictive distribution of the long-run action,
--   $$\mu(h)\,\sigma_L(h)+\big(1-\mu(h)\big)\,\delta_{c^*},$$
--   is the two-point lottery $\beta(h)\,c^*$ that plays $c^*$ with probability
--   $$\beta(h)=1-\mu(h)\,a(h)=\big(1-\mu(h)\big)+\mu(h)\,\sigma_L(h)(c^*)\in[0,1]$$
--   and $0$ otherwise;
--   3. the short-run profile is a best response to it: $\sigma_S(h)\in N\big(\beta(h)\,c^*\big)$.
--
--   This reduction to a one-parameter family of beliefs is what allows the proof of Lemma 3 to apply its compactness estimates, which are uniform in $\beta$, at every history.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Lemma 3, pp. 31-32; Lemma 2, p. 16

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, proof of Lemma 3, p. 32: "β_t = μ_t(ω_{c*}) + μ_t(ω_R)σ_t(c*)", the short-run players face the binary lottery β_t c* at every history of a Markov perfect equilibrium. -/
theorem lemma_3_binary_beliefs {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hcs : cstar ≠ G.toEnv.zero) (p : ℝ) (hp : 0 < p) (σ : G.toEnv.Strategy)
    (μ : G.toEnv.History → ℝ) (hm : G.toEnv.IsMarkovPerfect cstar 1 p σ μ)
    (h : G.toEnv.History) :
    1 - μ h * (σ.long h G.toEnv.zero).toReal ∈ Set.Icc (0 : ℝ) 1 ∧
    (σ.long h cstar).toReal = 1 - (σ.long h G.toEnv.zero).toReal ∧
    mixBelief (μ h) (σ.long h) cstar =
      G.toEnv.binary (1 - μ h * (σ.long h G.toEnv.zero).toReal) cstar ∧
    σ.short h ∈ G.toEnv.resp (G.toEnv.binary (1 - μ h * (σ.long h G.toEnv.zero).toReal) cstar) := by sorry

end ReputationExit
