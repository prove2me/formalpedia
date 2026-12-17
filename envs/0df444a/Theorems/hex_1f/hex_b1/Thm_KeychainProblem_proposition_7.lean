-- Prove2me | Theorems.hex_1f.hex_b1.Thm_KeychainProblem_proposition_7
-- name    : KeychainProblem.proposition_7
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:54.95865+00:00
-- url     : https://prove2.me/theorems/1fb15495-5480-5fbf-8751-c11b721df913
-- title:
--   Proposition 7 — (1 − 1/e)-approximation for WOBM against the Bayes optimal online policy
-- statement:
--   There is a $(1-1/e)$-approximation for the WOBM problem with arbitrary capacities. Precisely, a polynomial-time randomized algorithm outputs, on every instance, a policy whose expected reward over its coins is at least $(1-1/e)$ times the Bayes optimal online reward.
--
--   Differences from the source:
--   - reading: there is a (1 − 1/e)-approximation → there is a polynomial-time (randomized) algorithm achieving it; reason: Appendix G.1 (p. 45): 'we allow our algorithms to run polynomial in the support size of p'; without a time bound the Bayes optimal policy itself is a 1-approximation
--   - reading: where n is the number of offline nodes → no condition; reason: the clause only names n
--   - reading: a (1 − 1/e)-approximation algorithm → a polynomial-time randomized algorithm (|x|^k + k fair coins) whose output policy's expected reward over its coins is at least (1 − 1/e)·OPT; reason: the (1 − 1/e) guarantee comes from the XOS rounding of [20], which holds in expectation over the algorithm's randomness
--   - reading: polynomial time / O(POLY(n, m, |S|)) time (no machine model in the paper) → bit-model polynomial time (published CookPvsNP.PolyTimeComputable) on prefix-free codes in which every size parameter is written in unary and numbers are rationals; reason: the paper never fixes a computational model; one model is fixed for the whole mission and in it polynomial in the code length is polynomial in the paper's parameters
--   - encoding: prior p ∈ Δ(R≥0^{n×m}) over finitely many weight matrices → the support listed as (rational nonnegative weight matrix, positive rational probability) pairs summing to 1; capacities in unary; reason: an algorithm's input is a finite string; the support is given explicitly (G.1: time polynomial in |supp(p)|)
--   - encoding: the algorithm outputs a (deterministic) online policy → the algorithm outputs a finite table of (information set, offline node or none) pairs, executed as in Protocol 3 (a node is chosen only while it has capacity); reason: the paper's representation of deterministic WOBM policies (Appendix G.2)
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Proposition 7, p. 45

import Mathlib
import Definitions.hex_09.hex_9d.Def_KeychainProblem_WOBM

namespace KeychainProblem

/-- **Proposition 7** (WOBM Approximation) (Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The
Keychain Problem, arXiv:2509.06187v2, Proposition 7, p. 45; restated and proved on p. 48). There
is a `(1 − 1/e)`-approximation for the WOBM Problem: a polynomial-time randomized algorithm whose
output policy has expected reward (over its coins) at least `(1 − 1/e)` times the Bayes optimal
online reward, on every instance (any capacities `b`).

**Formalization Note.** "Approximation" is a polynomial-time algorithm (Appendix G.1, p. 45:
"we allow our algorithms to run polynomial in the support size of `p`"; without a time bound the
Bayes optimal policy itself would do). The guarantee is in expectation over the algorithm's fair
coins, as for the XOS rounding of [20] used in the proof. The printed clause "where n is the
number of offline nodes" names `n` and adds no condition. -/
theorem proposition_7 :
    ∃ (A : List Bool → List Bool) (k : ℕ),
      WOBMRandApproxAlgOn (fun _ => True) (1 - Real.exp (-1)) A k := by sorry

end KeychainProblem
