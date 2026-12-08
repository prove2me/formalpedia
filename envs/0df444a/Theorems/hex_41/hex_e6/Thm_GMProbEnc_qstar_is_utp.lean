-- Prove2me | Theorems.hex_41.hex_e6.Thm_GMProbEnc_qstar_is_utp
-- name    : GMProbEnc.qstar_is_utp
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:38.707888+00:00
-- url     : https://prove2.me/theorems/41e64d1f-5871-5ee5-86c6-f6e3479d9669
-- title:
--   Q* is an unapproximable trapdoor predicate under the QRA (Section 3.1, unlabelled)
-- statement:
--   **$Q^*$ is a UTP under the QRA** (Section 3.1, p. 279, unlabelled: "We conclude that, under the QRA, $Q^*$ is an unapproximable trapdoor predicate."). Assume the Quadratic Residuosity Assumption. Then $Q^*=\{Q_{n\#y}\mid n\#y\in S_{4k}\}$, with $N'=\{4k\}$, $S_{4k}=\{n\#y: n\in H_k,\ y\in Z_n^1$ a quadratic nonresidue$\}$, $\Omega_{n\#y}=Z_n^1$ and $Q_{n\#y}=Q_n$, is an unapproximable trapdoor predicate: it satisfies the data requirements of p. 277, clause (1) (unapproximable for all polynomials $P_1,P_2$), and clause (2) for some secret function $\sigma$: (a) uniform samplers for $\Omega^0_{n\#y}$ and $\Omega^1_{n\#y}$ in expected polynomial time, (b) a polynomially bounded secret with $Q_n$ computable in polynomial time from it, (c) constructibility: each pair $(n\#y,\sigma(n\#y))$ is output with probability $1/|S_{4k}|$ in expected polynomial time.
--
--   Differences from the source:
--   - reading: H_k = {n | n = p₁p₂, |p₁| = |p₂| = k} (pp. 278, 292) → p₁, p₂ odd, distinct primes of bit length k; reason: standing assumption of Section 6 (p. 291: 'In this section, p₁ and p₂ will be odd, distinct primes and n = p₁p₂'; Fact 4 needs it), and Section 3.1 refers to the Section 6 definitions (p. 278, 'Section 7' there); excluded: n = p² and n = 2p (only k = 2), where the Jacobi symbol and the residue counts of Fact 4 fail
--   - reading: QRA: 'Let P₁ be a fixed polynomial' (p. 292) → QRA quantifies over every polynomial P₁ (PosPoly); reason: Corollary 1's proof applies the QRA at an arbitrary P₁ (p. 295); the QRA is a hypothesis (a Prop), never an axiom
--   - reading: 'probabilistic polynomial time' for the exact samplers (trapdoor (2a), constructibility (2c)), the server Π and the encryption algorithms → Las Vegas expected polynomial time (LVAlg.IsExpPoly): a probabilistic polynomial-time trial (published CoinAlg.IsPPT) repeated with fresh coins until it succeeds, succeeding with probability ≥ 1/q(|input|); this is the restart form of expected polynomial time; reason: exact uniform sampling on a set whose size is not a power of 2 is impossible for a fair-coin machine with a worst-case time bound; the paper's own samplers are rejection loops (p. 279 'Else go to Step 1', p. 296 'terminates in expected time which is polynomial in k'); every probabilistic polynomial-time algorithm is such an algorithm
--   - reading: S_k a set of k-bit integers; σ : ⋃S_k → ℕ with |σ(x)| < Q(|x|) → S_k a set of k-bit strings (leading zeros allowed); σ(i) a bit string of length < Q(|i|); reason: an index n#y of Q* is a concatenation of binary strings (p. 278), so indices are strings; a natural number and its binary string carry the same information
--   - encoding: n#y the concatenation of the binary strings of n and y → n and y each written with 2k bits (big-endian, leading zeros allowed), so S_{4k} consists of 4k-bit strings; reason: the UTP requires indices of S_{4k} to have 4k bits; n < 2^{2k} and y < n
--   - reading: 'for a fraction 1/P(k)' of the elements of a set → at least a fraction: #{good} ≥ (1/P(k))·#set (#set ≤ P(k)·#good in ℕ for subsets); reason: the exact-fraction reading is equivalent for these lower bounds (a larger set only makes the circuit's task harder) and avoids non-integral cardinalities
--   - encoding: polynomials P with 1/P(k) → P : ℕ[X] with PosPoly P (P(k) ≥ 1 for every k); reason: 1/P(k) must be a positive real; every polynomial positive on ℕ is bounded above by one in ℕ[X] and the statements are monotone in P, so quantifying over ℕ[X] gives the same statements
--   - encoding: c_k (a minimum circuit size) grows faster than any polynomial in k → for every polynomial R, for all sufficiently large k (in N'), every circuit with the property has more than R(k) gates; reason: the paper's own phrasing of the QRA (p. 292); a minimum over an empty set of circuits is +∞, never 0
--   - encoding: circuits with an unspecified gate basis, size = number of gates, inputs 'enough Boolean inputs' → Circuit n m over AND/OR (fan-in 2) and NOT, size = number of gates; structured inputs written as fixed-width big-endian bit strings (bitsBE) or in the published self-delimiting codes encStr/encNat, a circuit with n inputs reading the first n bits padded with 0; reason: the paper fixes no basis or input format; every statement is a superpolynomial size bound, invariant under a change of basis and under polynomial-size re-encodings of the input
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Section 3.1, p. 279 (unlabelled)

import Mathlib
import Definitions.hex_f0.hex_2c.Def_GMProbEnc_QR

set_option autoImplicit false

open Polynomial

namespace GMProbEnc

open PPADSIS.SubexpSIS

/-- **`Q*` is an unapproximable trapdoor predicate under the QRA** (Goldwasser and Micali, J. Comput.
Syst. Sci. 28 (1984), Section 3.1, p. 279, unlabelled: "We conclude that, under the QRA, `Q*` is an
unapproximable trapdoor predicate."). Assuming the Quadratic Residuosity Assumption, the collection
`Q* = {Q_{n#y} | n#y ∈ S_{4k}}` satisfies the data requirements of p. 277 and clauses (1), (2a),
(2b) and (2c) for some secret function `σ`. -/
theorem qstar_is_utp (hQRA : QRA) : QStar.IsUTP := by sorry

end GMProbEnc
