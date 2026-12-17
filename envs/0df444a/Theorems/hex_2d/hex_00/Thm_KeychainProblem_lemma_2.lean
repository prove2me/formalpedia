-- Prove2me | Theorems.hex_2d.hex_00.Thm_KeychainProblem_lemma_2
-- name    : KeychainProblem.lemma_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:04:27.463028+00:00
-- url     : https://prove2.me/theorems/2d002436-68b0-573d-820e-1692a12e02ca
-- title:
--   Lemma 2 — a polynomial-time (α, ϵ)-approximation for XOS auctions gives one for MWLM
-- statement:
--   For any $\alpha\in(0,1]$ and $\epsilon\ge0$: a polynomial-time $(\alpha,\epsilon)$-approximation algorithm for Combinatorial Auctions implies a polynomial-time $(\alpha,\epsilon)$-approximation algorithm for Maximum Weight Laminar Matching. The auctions have normalized, monotone, XOS valuations, accessed through value, demand and supporting-price oracles.
--
--   Differences from the source:
--   - reading: polynomial time / O(POLY(n, m, |S|)) time (no machine model in the paper) → bit-model polynomial time (published CookPvsNP.PolyTimeComputable) on prefix-free codes in which every size parameter is written in unary and numbers are rationals; reason: the paper never fixes a computational model; one model is fixed for the whole mission and in it polynomial in the code length is polynomial in the paper's parameters
--   - reading: the auctioneer has access to value, demand and supporting price oracles (Definition 2) → an oracle algorithm is a polynomial-time next-message function on transcripts that halts within |x|^k + k rounds with transcripts of length ≤ |x|^k + k, on the explicit input x = (n, m, B) in unary, correct for every valid oracle (any maximizer / any supporting prices) whose answers have length ≤ B; valuations are rational-valued; reason: the paper leaves the oracle model implicit; B is the bit size of the valuations, which the bit model counts in the input size
--   - encoding: an allocation is a partition S_1, …, S_n of the items → an allocation gives each item to at most one buyer (items may stay unallocated); reason: valuations are monotone, so no optimum changes; it keeps instances with no buyer meaningful
--   - reading: laminar matching: M restricted to every G(t) is a matching (Definition 3) → every right node has at most one M-edge and every left node at most one M-edge into each R(t); reason: the paper's restatement on p. 12 and Definition 19 with b ≡ 1; it agrees with Definition 3 at every right node with a nonempty type set (all right nodes of the paper's instances)
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Lemma 2, p. 14

import Mathlib
import Definitions.hex_da.hex_b9.Def_KeychainProblem_Laminar
import Definitions.hex_3b.hex_d0.Def_KeychainProblem_Auctions

namespace KeychainProblem

/-- **Lemma 2** (Reduction to Combinatorial Auctions) (Deo-Campo Vuong, Kleinberg, Prasad, Xiao
and Xu, The Keychain Problem, arXiv:2509.06187v2, Lemma 2, p. 14). For any `α ∈ (0, 1]` and
`ϵ ≥ 0`, a polynomial time `(α, ϵ)`-approximation algorithm for the Combinatorial Auctions problem
(normalized, monotone, XOS valuations accessed through value, demand and supporting-price
oracles) implies a polynomial time `(α, ϵ)`-approximation algorithm for the Maximum Weight
Laminar Matching problem.

**Formalization Note.** The auction algorithm is a polynomial-time oracle algorithm
(`CAApproxOracleAlg`: polynomially many rounds and polynomial transcript length in the explicit
input `(n, m, B)`, correct for every valid oracle of every valid instance with rational
valuations); the MWLM algorithm is a deterministic bit-model polynomial-time algorithm. -/
theorem lemma_2 (α ϵ : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hϵ : 0 ≤ ϵ)
    (h : ∃ (next : List Bool → List Bool) (k : ℕ), CAApproxOracleAlg α ϵ next k) :
    ∃ A : List Bool → List Bool, MWLMApproxAlg α ϵ A := by sorry

end KeychainProblem
