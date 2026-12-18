-- Prove2me | Theorems.hex_36.hex_59.Thm_QAdviceGoodCodes_claim_6_5
-- name    : QAdviceGoodCodes.claim_6_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:26.010289+00:00
-- url     : https://prove2.me/theorems/3659db47-6321-533e-a5f6-0fc1035bcfe1
-- title:
--   Claim 6.5 (proof of Lemma 6.4) (p. 21): each Guesser round finds a new valid tuple with probability ≥ 1/(144Q²)
-- statement:
--   Let $\mathcal A$ be a quantum query algorithm with $t$-bit classical witnesses that makes $Q\ge1$ queries and decides the instances of size $\lambda$ of Definition 6.1, let $H\in Good$ and $\ell\le2^\lambda/3$, and run the Guesser of Figure 2 on $\mathcal A$. Let $G$ be the event that the sampled witness $w$ is good for $H$ ($\Pr[\mathcal A^{O[H,\{0,1\}^\lambda\times\Sigma^q]}(w)=1]\ge2/3$) and $E_i$ the event that round $i$ appends a pair $(x,v)\notin\Delta_{i-1}$ with $(x\|0^{q-\lambda},v)\in R_{C_\lambda,H}$. Then for every $i\in[\ell]$, $\Pr[E_i\mid E_{i-1}\wedge\dots\wedge E_1\wedge G]\ge\frac1{144Q(\lambda)^2}$, in the form
--   $$\Pr[E_1\wedge\dots\wedge E_i\wedge G]\ge\frac1{144Q^2}\Pr[E_1\wedge\dots\wedge E_{i-1}\wedge G].$$
--
--   Differences from the source:
--   - generalization: Good, the set of Definition 6.1 (defined from Corollary 5.24's algorithm) → any set Good of hash functions; reason: the argument uses only that the YES and NO instances are taken with H ∈ Good
--   - reading: "a QCMA algorithm 𝒜" for instances of size λ, with a t(λ)-bit witness and Q(λ) queries → a quantum query algorithm with t-bit classical witness and Q queries to O[H, E] that decides the YES/NO instances of Definition 6.1 at size λ with thresholds 2/3 and 1/3; reason: Figure 2's caption ("a successful QCMA verifier for the CISS problem") and the proof use exactly completeness and soundness on these instances
--   - reading: quantum query algorithm (Definition 4.1), unbounded time → published query model: unitaries U_0..U_Q interleaved with Q XOR queries, classical input (witness/advice, input string) in a basis state of the workspace, final standard-basis measurement post-processed into the output; reason: Definition 4.1 with unrestricted computation between queries; measurements deferred
--   - encoding: Pr[E_i | E_{i−1} ∧ … ∧ E_1 ∧ G] ≥ 1/(144Q²) → Pr[E_1 ∧ … ∧ E_i ∧ G] ≥ (1/(144Q²))·Pr[E_1 ∧ … ∧ E_{i−1} ∧ G]; reason: equivalent when the condition has positive probability; avoids conditioning on a null event
--   - encoding: Q(λ) oracle queries → Q ≥ 1; reason: the Guesser samples j ← {0, …, Q − 1}, which needs Q ≥ 1; a 0-query algorithm is a 1-query algorithm with a dummy query
-- source:
--   arXiv:2602.09385v2, Claim 6.5 (proof of Lemma 6.4), p. 21

import Mathlib
import Definitions.hex_03.hex_78.Def_QAdviceGoodCodes_QueryModel

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Claim 6.5 (proof of Lemma 6.4)** (arXiv:2602.09385v2, p. 21). Let `𝒜` be a quantum query
algorithm with `t`-bit classical witnesses making `Q ≥ 1` queries that decides the code
intersection subset size problem at size `λ` (Definition 6.1), `H ∈ Good`, `ℓ ≤ 2^λ/3`, and run
the Guesser of Figure 2 on `𝒜`. With `G` the event that the sampled witness is good for `H` and
`E_i` the event that round `i` appends a new point of `R_{C_λ,H}`: for every `i ∈ [ℓ]`,
`Pr[E_i | E_{i−1} ∧ ⋯ ∧ E_1 ∧ G] ≥ 1/(144Q(λ)²)`, written multiplicatively as
`Pr[E_1 ∧ ⋯ ∧ E_i ∧ G] ≥ (1/(144Q²)) · Pr[E_1 ∧ ⋯ ∧ E_{i−1} ∧ G]`. -/
theorem claim_6_5 {lam t : ℕ} {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (Good : Set (Hash lam)) (A : InputQueryAlg (Xc lam) (ZMod 2) (Fin t → Bool) Aux Bool)
    (hQ : 1 ≤ A.alg.T) (hA : DecidesCISS Good A) (H : Hash lam) (hH : H ∈ Good) (ℓ : ℕ)
    (hℓ : (ℓ : ℝ) ≤ (2 : ℝ) ^ lam / 3) (i : ℕ) (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    (1 / (144 * (A.alg.T : ℝ) ^ 2)) * guessEventPr A H (i - 1) ≤ guessEventPr A H i := by sorry

end QAdviceGoodCodes
