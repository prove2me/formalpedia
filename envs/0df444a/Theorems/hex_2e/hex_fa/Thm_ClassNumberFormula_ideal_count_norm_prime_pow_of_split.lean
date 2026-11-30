-- Prove2me | Theorems.hex_2e.hex_fa.Thm_ClassNumberFormula_ideal_count_norm_prime_pow_of_split
-- name    : ClassNumberFormula.ideal_count_norm_prime_pow_of_split
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T11:26:25.310076+00:00
-- url     : https://prove2.me/theorems/2efaae8c-803d-561e-967f-217ca2e55d1e
-- title:
--   Ideal count $p^k$ for a completely split prime
-- statement:
--   Suppose a rational prime $p$ factors in $\mathcal{O}_K$ as $p\mathcal{O}_K=\mathfrak{p}\mathfrak{q}$ with distinct primes of absolute norm $p$. Then every ideal of absolute norm $p^k$ is of the form $\mathfrak{p}^j\mathfrak{q}^{k-j}$ for a unique $0\le j\le k$, hence
--
--   $$
--   \#\{I:N(I)=p^k\}=k+1.
--   $$
--
--   **Formalization Note** Counting leaf for the split case of the local Euler factor.
-- source:
--   Neukirch, Algebraic Number Theory, Ch. I §8; unique factorization of ideals

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem ideal_count_norm_prime_pow_of_split (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (k : ℕ)
    (𝔭 𝔮 : Ideal (𝓞 K)) (hne : 𝔭 ≠ 𝔮) (hpI : 𝔭.IsPrime) (hqI : 𝔮.IsPrime)
    (hnormp : Ideal.absNorm 𝔭 = p) (hnormq : Ideal.absNorm 𝔮 = p)
    (hfact : Ideal.span {(p : 𝓞 K)} = 𝔭 * 𝔮) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) = (k + 1 : ℂ) := by sorry

end ClassNumberFormula
