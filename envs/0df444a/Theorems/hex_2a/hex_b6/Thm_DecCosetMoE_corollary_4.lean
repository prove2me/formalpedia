-- Prove2me | Theorems.hex_2a.hex_b6.Thm_DecCosetMoE_corollary_4
-- name    : DecCosetMoE.corollary_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:31.822487+00:00
-- url     : https://prove2.me/theorems/2ab67807-a956-52dd-8eff-244efca2f23b
-- title:
--   Corollary 4 (Computational Decisional Coset Monogamy without auxiliary information)
-- statement:
--   With no auxiliary information ($pp=z_{1,B}=z_{2,B}=z_{1,C}=z_{2,C}=\perp$), assume post-quantum iO (the experiment's obfuscator) and post-quantum subspace-hiding obfuscation ($N=4n$, $d_0=2n$, $d_1=3n$). For every $n(\lambda)=\lambda^\epsilon$ with $\epsilon>0$, with the membership programs padded to a sufficiently large polynomial size, every QPT triplet wins Comp-Decisional-Coset-MOE with probability at most $\frac12+\mathrm{negl}(\lambda)$.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - generalization: one fixed universal gate set (implicit) → every gate set G; reason: the statement holds for each gate set, in particular for the fixed one
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - reading: "all circuits compared using iO are padded to the same size" → the membership (and ciphertext) programs are padded to any size at least some polynomial p₀ chosen after the primitives; reason: the hybrids compare circuits of one padded size; the pad must accommodate the hybrid circuits
--   - generalization: the canonical circuits P_{A+s} (and P_{m,r}, Q_0, Q_1) → any deterministic polynomial-time circuit construction with that functionality and a size depending only on λ (and the hard-coded circuits' sizes); reason: the paper fixes no circuit; the canonical one is an instance
--   - encoding: n = λ^ϵ → n(λ) = ⌈λ^ϵ⌉; reason: n must be a natural number
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Corollary 4, p. 76

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Corollary 4 (Computational Decisional Coset Monogamy without auxiliary information)**
(arXiv:2608.18841v2, Corollary 4, pp. 76–77). Comp-Decisional-Coset-MOE with no auxiliary
information (`pp = z_{1,B} = z_{2,B} = z_{1,C} = z_{2,C} = ⊥`). Assume post-quantum secure iO (the
experiment's obfuscator `O`) and post-quantum secure subspace-hiding obfuscation (for `N = 4n`,
`d0 = 2n`, `d1 = 3n`). Then for every `n(λ) = λ^ϵ` (`ϵ > 0`; rounded up), with the membership
programs padded to a sufficiently large common size, every QPT triplet wins with probability at
most `1/2 + negl(λ)`. -/
theorem corollary_4 (G : GateSet) (O : Obfuscator) (hO : IsIO G O) (ε : ℝ) (hε : 0 < ε)
    (n : ℕ → ℕ) (hn : ∀ lam : ℕ, n lam = ⌈(lam : ℝ) ^ ε⌉₊) (hsho : SHOExists G n) :
    ∃ p₀ : Polynomial ℕ, ∀ (mem : MemBuilder) (sz : ℕ → ℕ), mem.Valid sz →
      (∀ N, p₀.eval N ≤ sz N) → ∀ A B C : QAlg G,
        NegBound (compMoEWin O mem n AuxGen.none A B C) fun _ => 1 / 2 := by sorry

end DecCosetMoE
