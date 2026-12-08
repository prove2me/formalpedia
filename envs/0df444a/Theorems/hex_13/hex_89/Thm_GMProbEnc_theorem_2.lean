-- Prove2me | Theorems.hex_13.hex_89.Thm_GMProbEnc_theorem_2
-- name    : GMProbEnc.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:32.742182+00:00
-- url     : https://prove2.me/theorems/1389b4d0-d847-52a9-9c1c-3c91b2257b5f
-- title:
--   Theorem 2 — revealing a random quadratic nonresidue does not help (corrected: under the QRA)
-- statement:
--   **Theorem 2** (p. 295), under the QRA. Let $P_1$ and $P_2$ be polynomials. For each $k$ let $E_k\subseteq H_k$ contain (at least) a fraction $1/P_1(k)$ of the integers in $H_k$, and for each $n\in E_k$ let $S_n$ contain (at least) a $1/P_2(k)$ fraction of the quadratic nonresidues in $Z_n^1$. Then for all polynomials $Q$, for all sufficiently large $k$, every circuit $C[\cdot,\cdot,\cdot]$ with three $2k$-bit inputs such that $C[n,s,x]=Q_n(x)$ for all $n\in E_k$, $s\in S_n$ and $x\in Z_n^1$ has more than $Q(k)$ gates.
--
--   Differences from the source:
--   - correction: Theorem 2 printed without 'under the QRA' → the QRA is a hypothesis; reason: unconditionally the statement would be a superpolynomial circuit lower bound for an explicit problem, which the paper does not prove; its proof invokes the QRA (p. 296, part (3) 'By the QRA'), Section 3.1 says Q* is unapproximable by 'Theorem 2 (Section 7), under the Quadratic Residuosity Assumption' (p. 278), and the remark after Corollary 2 says 'assuming the QRA' (p. 297); no case of the printed hypotheses is excluded beyond adding the assumption
--   - reading: H_k = {n | n = p₁p₂, |p₁| = |p₂| = k} (pp. 278, 292) → p₁, p₂ odd, distinct primes of bit length k; reason: standing assumption of Section 6 (p. 291: 'In this section, p₁ and p₂ will be odd, distinct primes and n = p₁p₂'; Fact 4 needs it), and Section 3.1 refers to the Section 6 definitions (p. 278, 'Section 7' there); excluded: n = p² and n = 2p (only k = 2), where the Jacobi symbol and the residue counts of Fact 4 fail
--   - reading: QRA: 'Let P₁ be a fixed polynomial' (p. 292) → QRA quantifies over every polynomial P₁ (PosPoly); reason: Corollary 1's proof applies the QRA at an arbitrary P₁ (p. 295); the QRA is a hypothesis (a Prop), never an axiom
--   - reading: 'for a fraction 1/P(k)' of the elements of a set → at least a fraction: #{good} ≥ (1/P(k))·#set (#set ≤ P(k)·#good in ℕ for subsets); reason: the exact-fraction reading is equivalent for these lower bounds (a larger set only makes the circuit's task harder) and avoids non-integral cardinalities
--   - encoding: polynomials P with 1/P(k) → P : ℕ[X] with PosPoly P (P(k) ≥ 1 for every k); reason: 1/P(k) must be a positive real; every polynomial positive on ℕ is bounded above by one in ℕ[X] and the statements are monotone in P, so quantifying over ℕ[X] gives the same statements
--   - encoding: c_k (a minimum circuit size) grows faster than any polynomial in k → for every polynomial R, for all sufficiently large k (in N'), every circuit with the property has more than R(k) gates; reason: the paper's own phrasing of the QRA (p. 292); a minimum over an empty set of circuits is +∞, never 0
--   - encoding: circuits with an unspecified gate basis, size = number of gates, inputs 'enough Boolean inputs' → Circuit n m over AND/OR (fan-in 2) and NOT, size = number of gates; structured inputs written as fixed-width big-endian bit strings (bitsBE) or in the published self-delimiting codes encStr/encNat, a circuit with n inputs reading the first n bits padded with 0; reason: the paper fixes no basis or input format; every statement is a superpolynomial size bound, invariant under a change of basis and under polynomial-size re-encodings of the input
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Theorem 2, p. 295

import Mathlib
import Definitions.hex_f0.hex_2c.Def_GMProbEnc_QR

set_option autoImplicit false

open Polynomial

namespace GMProbEnc

open PPADSIS.SubexpSIS

/-- **Theorem 2** (Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), p. 295), under the QRA.
Let `P₁, P₂` be polynomials. For each `k` let `E_k ⊆ H_k` contain (at least) a fraction `1/P₁(k)` of
the integers in `H_k`, and for each `n ∈ E_k` let `S_n` contain (at least) a `1/P₂(k)` fraction of the
quadratic nonresidues in `Z_n^1`. Then for every polynomial `Q`, for all sufficiently large `k`, every
circuit `C[·,·,·]` (three `2k`-bit inputs) with `C[n, s, x] = Q_n(x)` for all `n ∈ E_k`, `s ∈ S_n`,
`x ∈ Z_n^1` has more than `Q(k)` gates. -/
theorem theorem_2 (hQRA : QRA) (P₁ P₂ : ℕ[X]) (hP₁ : PosPoly P₁) (hP₂ : PosPoly P₂)
    (E : ℕ → Finset ℕ) (hE : ∀ k, E k ⊆ H k) (hEfrac : ∀ k, (H k).card ≤ P₁.eval k * (E k).card)
    (S : ℕ → Finset ℕ) (hS : ∀ k, ∀ n ∈ E k, S n ⊆ NonRes n)
    (hSfrac : ∀ k, ∀ n ∈ E k, (NonRes n).card ≤ P₂.eval k * (S n).card) (Q : ℕ[X]) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ C : Circuit (2 * k + 2 * k + 2 * k) 1,
      (∀ n ∈ E k, ∀ s ∈ S n, ∀ x ∈ Zone n, C.bit (qrInput3 k n s x) = Qn n x) →
        Q.eval k < C.size := by sorry

end GMProbEnc
