-- Prove2me | Theorems.hex_48.hex_83.Thm_KeychainProblem_theorem_2
-- name    : KeychainProblem.theorem_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:34.05004+00:00
-- url     : https://prove2.me/theorems/4883bf0b-de17-5ec2-9a7e-8530b8f36c45
-- title:
--   Theorem 2 — assuming P ≠ NP, no polynomial-time (4063/4064 + δ)-approximation for Probabilistic Scenarios
-- statement:
--   Assume $P\neq NP$. Then for every $\delta>0$ there is no polynomial-time algorithm for the Probabilistic Scenarios problem that guarantees a $\big(\frac{4063}{4064}+\delta\big)$-approximation: none outputs, on every valid instance, a policy with reward $\ge\big(\frac{4063}{4064}+\delta\big)\mathrm{OPT}$.
--
--   Differences from the source:
--   - encoding: assuming P ≠ NP → PneNP := CookPvsNP.P Bool ≠ CookPvsNP.NP Bool (published Turing-machine classes over {0,1}); reason: Lean convention for the standard hypothesis
--   - reading: polynomial time / O(POLY(n, m, |S|)) time (no machine model in the paper) → bit-model polynomial time (published CookPvsNP.PolyTimeComputable) on prefix-free codes in which every size parameter is written in unary and numbers are rationals; reason: the paper never fixes a computational model; one model is fixed for the whole mission and in it polynomial in the code length is polynomial in the paper's parameters
--   - encoding: prior p ∈ Δ(S) with real probabilities → the support S listed with positive rational probabilities summing to 1; reason: an algorithm's input is a finite string; the support is given explicitly as in the paper
--   - encoding: the algorithm outputs a (deterministic exploitative) policy → the algorithm outputs a finite table of (information set, key or ⊥) pairs, executed by Protocol 2; its reward is that of the executed policy; reason: the paper's own representation of such policies (p. 11, Protocol 2); the reward is computed for the executed policy, so no admissibility is assumed
--   - reading: no polynomial time algorithm (assuming P ≠ NP) → no deterministic polynomial-time algorithm; reason: hardness under P ≠ NP is about deterministic algorithms (P is a deterministic class); excluding randomized algorithms too would need a stronger hypothesis such as NP ⊄ BPP, which the paper does not assume
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Theorem 2, p. 16

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity
import Definitions.hex_81.hex_92.Def_KeychainProblem_Scenarios

namespace KeychainProblem

/-- **Theorem 2** (Probabilistic Scenarios Hardness of Approximation) (Deo-Campo Vuong, Kleinberg,
Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Theorem 2, p. 16; proof in
Appendix E.4, pp. 39–41). Assuming `P ≠ NP`, for every `δ > 0` there is no polynomial time
algorithm for the Probabilistic Scenarios problem that guarantees a `(4063/4064 + δ)`-approximation.

**Formalization Note.** An algorithm is deterministic, bit-model polynomial time on instance
codes, and outputs a policy table executed by Protocol 2; a `β`-approximation guarantees reward
`≥ β · OPT` on every valid instance, `OPT` the Bayes optimum over all policies
(`ScenApproxAlg β 0`). `P ≠ NP` is `PneNP`. -/
theorem theorem_2 (hP : PneNP) (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∃ A : List Bool → List Bool, ScenApproxAlg (4063 / 4064 + δ) 0 A := by sorry

end KeychainProblem
