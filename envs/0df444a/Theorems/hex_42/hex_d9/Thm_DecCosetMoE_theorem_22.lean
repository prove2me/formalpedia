-- Prove2me | Theorems.hex_42.hex_d9.Thm_DecCosetMoE_theorem_22
-- name    : DecCosetMoE.theorem_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:23.754678+00:00
-- url     : https://prove2.me/theorems/42d9d3b4-1c96-5b8e-a0ab-1bd3f19a6336
-- title:
--   Theorem 22 (Computational Decisional Coset Monogamy with auxiliary information)
-- statement:
--   Assume post-quantum iO (the obfuscator of the experiment) and post-quantum subspace-hiding obfuscation for $N=4n$, $d_0=2n$, $d_1=3n$. For every polynomially bounded $n(\lambda)\in\omega(\log\lambda)$, with the membership programs padded to a sufficiently large polynomial size, every QPT triplet $(A,B,C)$ and every auxiliary-information generator satisfying Definition 39 win Comp-Decisional-Coset-MOE (Definition 40) with probability at most $\frac12+\mathrm{negl}(\lambda)$.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - generalization: one fixed universal gate set (implicit) → every gate set G; reason: the statement holds for each gate set, in particular for the fixed one
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - reading: "all circuits compared using iO are padded to the same size" → the membership (and ciphertext) programs are padded to any size at least some polynomial p₀ chosen after the primitives; reason: the hybrids compare circuits of one padded size; the pad must accommodate the hybrid circuits
--   - generalization: the canonical circuits P_{A+s} (and P_{m,r}, Q_0, Q_1) → any deterministic polynomial-time circuit construction with that functionality and a size depending only on λ (and the hard-coded circuits' sizes); reason: the paper fixes no circuit; the canonical one is an instance
--   - reading: n = n(λ) "a polynomial function in λ" (Definition 40) in ω(log λ) → n polynomially bounded and superlogarithmic; reason: Definition 40 and the theorem
--   - reading: "assume post-quantum secure iO and shO" → the experiment's obfuscator O satisfies IsIO, and some secure shO with (N, d0, d1) = (4n, 2n, 3n) exists; reason: the experiment uses the assumed iO; shO is used only in the proof (Theorem 9's parameters)
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Theorem 22, p. 74

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Theorem 22 (Computational Decisional Coset Monogamy with auxiliary information)**
(arXiv:2608.18841v2, Theorem 22, p. 74). Assume post-quantum secure iO (the obfuscator `O` of the
experiment) and post-quantum secure subspace-hiding obfuscation for `N = 4n`, `d0 = 2n`, `d1 = 3n`.
Then for every polynomially bounded `n = n(λ) ∈ ω(log λ)` — with the membership programs
`P_{A+s}`, `P_{A^⊥+t}` padded to a sufficiently large common size (some polynomial `p₀`; "all
circuits compared using iO below are padded to the same size", p. 72) — every QPT triplet
`(A, B, C)` and every auxiliary-information generator satisfying Definition 39 win
Comp-Decisional-Coset-MOE (Definition 40) with probability at most `1/2 + negl(λ)`. -/
theorem theorem_22 (G : GateSet) (O : Obfuscator) (hO : IsIO G O) (n : ℕ → ℕ) (hn : SuperLog n)
    (hnp : PolyBounded n) (hsho : SHOExists G n) :
    ∃ p₀ : Polynomial ℕ, ∀ (mem : MemBuilder) (sz : ℕ → ℕ), mem.Valid sz →
      (∀ N, p₀.eval N ≤ sz N) → ∀ Aux : AuxGen, Aux.Def39 G n → ∀ A B C : QAlg G,
        NegBound (compMoEWin O mem n Aux A B C) fun _ => 1 / 2 := by sorry

end DecCosetMoE
