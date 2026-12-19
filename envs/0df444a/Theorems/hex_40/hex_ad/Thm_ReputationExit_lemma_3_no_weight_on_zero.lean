-- Prove2me | Theorems.hex_40.hex_ad.Thm_ReputationExit_lemma_3_no_weight_on_zero
-- name    : ReputationExit.lemma_3_no_weight_on_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:15:46.817878+00:00
-- url     : https://prove2.me/theorems/40ad7143-1776-5c73-95f0-4ac6a73e3c4e
-- title:
--   Lemma 3 proof: high continuation after $c^*$ rules out weight on $0$
-- statement:
--   This is the indifference contradiction in the **proof of Lemma 3** of Luo, *Reputation in the Shadow of Exit* (Appendix, p. 31): "$f(a,c^*)[v(a,c^*)+V_*(\eta)]\ge f(a,c^*)[v(a,c^*)+V_*]-(1-\xi)\varepsilon\ge f(a,0)[v(a,0)+\bar V_0]+\xi\varepsilon>f(a,0)[v(a,0)+\bar V_0]$ … This contradicts the indifference condition required for mixing."
--
--   Let $G$ be a stage game satisfying the standing assumptions and Assumption 1. Consider the game with types $\{\omega_R,\omega_{c^*}\}$, where $c^*\neq0$ and the prior probability $p$ of the rational type is positive. Let $(\sigma,\mu)$ be a Markov perfect equilibrium without discounting. Write:
--
--   - $\mu(h)$ for the belief at history $h$ that the long-run player is rational;
--   - $a(h)=\sigma_L(h)(0)$ for the probability that the rational type plays $0$;
--   - $V(h\mid\sigma)$ for the rational type's equilibrium continuation value at $h$.
--
--   Let $\varepsilon>0$ be a uniform strict incentive margin: for all $\beta\in[0,1]$ and $\alpha\in N(\beta c^*)$,
--   $$f(\alpha,0)\big[v(\alpha,0)+\bar V_0\big]+\varepsilon\le f(\alpha,c^*)\big[v(\alpha,c^*)+V_*\big],$$
--   where $f(\alpha,c)[v(\alpha,c)+V]$ abbreviates $\mathbb E_\alpha[fv]+\mathbb E_\alpha[f]\,V$. Let $h$ be a history such that after playing $c^*$ at $h$ the continuation value is at least $V_*-\varepsilon/2$, whatever public signal $y$ is realized:
--   $$V\big(h\,(y,c^*)\mid\sigma\big)\ge V_*-\varepsilon/2\quad\text{for all }y.$$
--   Then the rational type puts no weight on $0$ at $h$:
--   $$\sigma_L(h)(0)=0 .$$
--
--   Playing $0$ reveals rationality and yields at most $f(a,0)[v(a,0)+\bar V_0]$. Playing $c^*$ yields at least $f(a,c^*)[v(a,c^*)+V_*-\varepsilon/2]$, which is strictly larger by the margin and $f<1$. So $0$ is not a best reply and cannot be in the support of an equilibrium strategy.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Lemma 3, pp. 30-32

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, proof of Lemma 3, p. 31: the uniform margin contradicts the indifference required for mixing. -/
theorem lemma_3_no_weight_on_zero {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hcs : cstar ≠ G.toEnv.zero) (p : ℝ) (hp : 0 < p) (σ : G.toEnv.Strategy)
    (μ : G.toEnv.History → ℝ) (hm : G.toEnv.IsMarkovPerfect cstar 1 p σ μ) (ε : ℝ) (hε : 0 < ε)
    (hmar : ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ G.toEnv.resp (G.toEnv.binary β cstar),
      G.toEnv.pay r G.toEnv.zero + G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic 1 + ε ≤
        G.toEnv.pay r cstar + G.toEnv.surv r cstar * G.toEnv.lowerStackelberg 1)
    (h : G.toEnv.History)
    (hch : ∀ y, G.toEnv.lowerStackelberg 1 - ε / 2 ≤
      G.toEnv.contValue 1 σ.long σ.short (h ++ [(y, cstar)])) :
    σ.long h G.toEnv.zero = 0 := by sorry

end ReputationExit
