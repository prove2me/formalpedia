-- Prove2me | Theorems.hex_10.hex_c1.Thm_KeychainProblem_proposition_3
-- name    : KeychainProblem.proposition_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:52.753245+00:00
-- url     : https://prove2.me/theorems/10c165bb-8d9f-569f-91e7-11a93d6a1b7c
-- title:
--   Proposition 3 — black-box prior: (1 − 1/e, ϵ)-approximate policy with probability 1 − δ from few samples
-- statement:
--   In the black-box prior setting there are a constant $C$, a sample-count rule $N$ and a polynomial-time randomized algorithm with the following properties, for every valid instance and all $\epsilon>0$, $\delta\in(0,1)$:
--   - the sample count satisfies $N\le C\,\frac{m^2|O|^2}{\epsilon^2}\ln\frac{n|O|}{\delta}$;
--   - with probability at least $1-\delta$ over $N$ scenarios sampled i.i.d. from $p$, the algorithm outputs a policy whose expected reward over its own coins is at least $(1-1/e)\,\mathrm{OPT}-\epsilon$.
--
--   The algorithm receives $n,m,|S|,|O|,\lceil1/\epsilon\rceil,\lceil1/\delta\rceil$ in unary and the samples, so its running time is polynomial in $\epsilon^{-1},\delta^{-1},n,m,|S|$.
--
--   Differences from the source:
--   - reading: O(POLY(ϵ⁻¹, δ⁻¹, n, m, |S|)) time, prior known only through samples → bit-model polynomial time in an input holding n, m, |S|, |O|, ⌈1/ϵ⌉, ⌈1/δ⌉ in unary and the sampled scenarios (without probabilities); reason: Algorithm 2 (p. 38) uses |O| to set its sample size; unary parameters make polynomial in the input length the printed bound
--   - reading: O((m²|O|²/ϵ²) ln(n|O|/δ)) samples → N ≤ C·(m²|O|²/ϵ²)·ln(n|O|/δ) with C > 0 and the rule N fixed before the instance; reason: the usual meaning of O(·) as a bound uniform over instances; for a valid instance n ≥ 1, so ln(n|O|/δ) > 0 for δ < 1 unless |O| = 0, where the bound is 0 and OPT = 0
--   - reading: for any δ > 0 → δ ∈ (0, 1); reason: for δ ≥ 1 'probability at least 1 − δ' is vacuous and the printed sample bound can be negative (ln(n|O|/δ) < 0); every meaningful case is covered
--   - reading: a (1 − 1/e)-approximation algorithm → a polynomial-time randomized algorithm (|x|^k + k fair coins) whose output policy's expected reward over its coins is at least (1 − 1/e)·OPT; reason: the (1 − 1/e) guarantee comes from the XOS rounding of [20], which holds in expectation over the algorithm's randomness
--   - encoding: prior p ∈ Δ(S) with real probabilities → the support S listed with positive rational probabilities summing to 1; reason: an algorithm's input is a finite string; the support is given explicitly as in the paper
--   - encoding: the algorithm outputs a (deterministic exploitative) policy → the algorithm outputs a finite table of (information set, key or ⊥) pairs, executed by Protocol 2; its reward is that of the executed policy; reason: the paper's own representation of such policies (p. 11, Protocol 2); the reward is computed for the executed policy, so no admissibility is assumed
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Proposition 3, p. 16

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity
import Definitions.hex_81.hex_92.Def_KeychainProblem_Scenarios

namespace KeychainProblem

/-- **Proposition 3** (Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem,
arXiv:2509.06187v2, Proposition 3, p. 16; Algorithm 2, p. 38). In the black-box prior setting
there is a polynomial-time (randomized) algorithm and a sample-count rule `N` with
`N ≤ C · (m²|O|²/ϵ²) · ln(n|O|/δ)` such that, for every valid instance and all `ϵ > 0`,
`δ ∈ (0, 1)`, with probability at least `1 − δ` over `N` scenarios sampled i.i.d. from the prior
`p`, the algorithm (given `n, m, |S|, |O|, ⌈1/ϵ⌉, ⌈1/δ⌉` in unary and the samples) outputs a
policy whose expected reward over its own coins is at least `(1 − 1/e) · OPT − ϵ`.

**Formalization Note.** The prior is accessed only through the samples (scenarios without their
probabilities). Time is bit-model polynomial in the input, whose length is polynomial in
`ϵ⁻¹, δ⁻¹, n, m, |S|` (and `N`); the output policy is a table executed by Protocol 2; the
`(1 − 1/e)` guarantee is in expectation over the algorithm's fair coins (the guarantee of the
XOS rounding of [20]); `OPT` is the Bayes optimum over all policies. The constant `C` and the
rule `N` are fixed before the instance. The sample bound is the printed one; for a valid
instance `n ≥ 1`, so the argument of `ln` is positive unless `|O| = 0`, where the bound is `0`
(and `OPT = 0`). -/
theorem proposition_3 :
    ∃ (Cst : ℝ) (Nrule : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℕ) (A : List Bool → List Bool) (k : ℕ),
      0 < Cst ∧ PolyTime A ∧
      ∀ I : ScenInst, I.Valid → ∀ ϵ δ : ℝ, 0 < ϵ → 0 < δ → δ < 1 →
        (Nrule I.n I.maxRounds I.S.length I.infoSets.card ϵ δ : ℝ) ≤
            Cst * (((I.maxRounds : ℝ) ^ 2 * (I.infoSets.card : ℝ) ^ 2 / ϵ ^ 2) *
              Real.log ((I.n : ℝ) * (I.infoSets.card : ℝ) / δ)) ∧
        1 - δ ≤ sampleProb I (Nrule I.n I.maxRounds I.S.length I.infoSets.card ϵ δ)
          (fun ω =>
            ∃ Λ : (Fin (coinLen k (blackBoxInput I ϵ δ ω)) → Bool) →
                  List (List (Finset (Fin I.n)) × Option (Fin I.n)),
              (∀ r, randRun A (blackBoxInput I ϵ δ ω) r = (tableCode (Λ r)).enc) ∧
              (1 - Real.exp (-1)) * scenOPT I - ϵ ≤
                coinAvg (coinLen k (blackBoxInput I ϵ δ ω))
                  (fun r => scenReward I (protocol2 (tablePolicy (Λ r))))) := by sorry

end KeychainProblem
