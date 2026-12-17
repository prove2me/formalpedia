-- Prove2me | Theorems.hex_3b.hex_a3.Thm_KeychainProblem_proposition_6
-- name    : KeychainProblem.proposition_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:57:40.553613+00:00
-- url     : https://prove2.me/theorems/3ba3029a-f29d-51a0-83c1-4f10866cf341
-- title:
--   Proposition 6 — many correct keys with dueling key pairs: computing a Bayes optimal policy is APX-hard
-- statement:
--   It is APX-hard to compute a Bayes optimal policy for the Keychain problem with many correct keys and a succinct prior with dueling key pairs. There is a constant $c\in(0,1)$ such that, assuming $P\neq NP$, no polynomial-time per-round decision procedure has a policy with expected reward at least $c\cdot\mathrm{OPT}$ on every valid instance.
--
--   Differences from the source:
--   - reading: APX-hard (undefined in the paper) → ∃ c ∈ (0, 1), assuming P ≠ NP no polynomial-time algorithm achieves a c-approximation; reason: the proof concludes (p. 34) that a constant-factor approximation 'does not exist unless P = NP'
--   - reading: compute a policy (exponentially many histories under a succinct prior) → a polynomial-time per-round decision procedure: (instance, history, current keychain) ↦ key to play or ⊥; reason: the only polynomial-size way to output such a policy
--   - encoding: keys 2i − 1, 2i of pair i (1-based) → keys 2i, 2i + 1 of pair i (0-based); reason: Lean index convention
--   - encoding: assuming P ≠ NP → PneNP := CookPvsNP.P Bool ≠ CookPvsNP.NP Bool (published Turing-machine classes over {0,1}); reason: Lean convention for the standard hypothesis
--   - reading: polynomial time / O(POLY(n, m, |S|)) time (no machine model in the paper) → bit-model polynomial time (published CookPvsNP.PolyTimeComputable) on prefix-free codes in which every size parameter is written in unary and numbers are rationals; reason: the paper never fixes a computational model; one model is fixed for the whole mission and in it polynomial in the code length is polynomial in the paper's parameters
--   - reading: no polynomial time algorithm (assuming P ≠ NP) → no deterministic polynomial-time algorithm; reason: hardness under P ≠ NP is about deterministic algorithms (P is a deterministic class); excluding randomized algorithms too would need a stronger hypothesis such as NP ⊄ BPP, which the paper does not assume
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Proposition 6, p. 32

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity
import Definitions.hex_46.hex_1b.Def_KeychainProblem_ManyKeys

namespace KeychainProblem

/-- **Proposition 6** (Many Correct Keys APX-Hardness) (Deo-Campo Vuong, Kleinberg, Prasad, Xiao
and Xu, The Keychain Problem, arXiv:2509.06187v2, Proposition 6, p. 32; proof pp. 33–34). It is
APX-hard to compute a Bayes optimal policy for the Keychain problem with many correct keys and a
succinct prior with dueling key pairs: there is a constant `c ∈ (0, 1)` such that, assuming
`P ≠ NP`, no polynomial-time algorithm computes, on every instance, a policy whose expected reward
is at least `c` times the Bayes optimum.

**Formalization Note.** "APX-hard" is read as hardness of approximation within some constant
factor `c < 1` under `P ≠ NP` (the conclusion of the proof, p. 34: "Such an algorithm does not
exist unless P = NP"). The prior is succinct (one probability per pair) and a policy has
exponentially many histories, so an algorithm computes its policy as a polynomial-time per-round
decision procedure (`DuelPerRoundApprox`: on the instance, history and current keychain it
outputs the key to play). The constant `c` is chosen before the instances. -/
theorem proposition_6 :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      (PneNP → ¬ ∃ A : List Bool → List Bool, DuelPerRoundApprox c A) := by sorry

end KeychainProblem
