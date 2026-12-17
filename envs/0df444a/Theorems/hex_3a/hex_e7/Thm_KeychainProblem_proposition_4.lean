-- Prove2me | Theorems.hex_3a.hex_e7.Thm_KeychainProblem_proposition_4
-- name    : KeychainProblem.proposition_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:58.677476+00:00
-- url     : https://prove2.me/theorems/3ae725a5-3c7d-58e3-b166-3faea9de4de5
-- title:
--   Proposition 4 — assuming P ≠ NP, no polynomial-time (4063/4064 + ϵ)-approximation for the Philosopher Inequality
-- statement:
--   For the Philosopher Inequality edge-weighted online bipartite matching problem (unit capacities), assuming $P\neq NP$, there is no polynomial-time $\big(\frac{4063}{4064}+\epsilon\big)$-approximation algorithm, for any $\epsilon>0$.
--
--   Differences from the source:
--   - encoding: assuming P ≠ NP → PneNP := CookPvsNP.P Bool ≠ CookPvsNP.NP Bool (published Turing-machine classes over {0,1}); reason: Lean convention for the standard hypothesis
--   - reading: polynomial time / O(POLY(n, m, |S|)) time (no machine model in the paper) → bit-model polynomial time (published CookPvsNP.PolyTimeComputable) on prefix-free codes in which every size parameter is written in unary and numbers are rationals; reason: the paper never fixes a computational model; one model is fixed for the whole mission and in it polynomial in the code length is polynomial in the paper's parameters
--   - encoding: prior p ∈ Δ(R≥0^{n×m}) over finitely many weight matrices → the support listed as (rational nonnegative weight matrix, positive rational probability) pairs summing to 1; capacities in unary; reason: an algorithm's input is a finite string; the support is given explicitly (G.1: time polynomial in |supp(p)|)
--   - encoding: the algorithm outputs a (deterministic) online policy → the algorithm outputs a finite table of (information set, offline node or none) pairs, executed as in Protocol 3 (a node is chosen only while it has capacity); reason: the paper's representation of deterministic WOBM policies (Appendix G.2)
--   - reading: no polynomial time algorithm (assuming P ≠ NP) → no deterministic polynomial-time algorithm; reason: hardness under P ≠ NP is about deterministic algorithms (P is a deterministic class); excluding randomized algorithms too would need a stronger hypothesis such as NP ⊄ BPP, which the paper does not assume
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Proposition 4, p. 16

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity
import Definitions.hex_09.hex_9d.Def_KeychainProblem_WOBM

namespace KeychainProblem

/-- **Proposition 4** (Online Bipartite Matching Approximation) (Deo-Campo Vuong, Kleinberg,
Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Proposition 4, p. 16). For the
Philosopher Inequality Edge-Weighted Online Bipartite Matching problem, assuming `P ≠ NP`, there
is no polynomial time `(4063/4064 + ϵ)`-approximation algorithm, for any `ϵ > 0`.

**Formalization Note.** Edge-weighted online bipartite matching is WOBM with unit capacities
(`WOBMInst.UnitCap`); deterministic bit-model polynomial-time algorithms outputting an executed
information-set policy; a `β`-approximation has reward `≥ β · OPT` against the Bayes optimal
online policy. -/
theorem proposition_4 (hP : PneNP) (ϵ : ℝ) (hϵ : 0 < ϵ) :
    ¬ ∃ A : List Bool → List Bool,
      WOBMApproxAlgOn WOBMInst.UnitCap (4063 / 4064 + ϵ) 0 A := by sorry

end KeychainProblem
