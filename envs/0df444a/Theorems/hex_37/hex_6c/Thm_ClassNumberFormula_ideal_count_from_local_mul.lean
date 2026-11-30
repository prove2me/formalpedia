-- Prove2me | Theorems.hex_37.hex_6c.Thm_ClassNumberFormula_ideal_count_from_local_mul
-- name    : ClassNumberFormula.ideal_count_from_local_mul
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T10:04:38.072181+00:00
-- url     : https://prove2.me/theorems/376c9800-2a27-4788-b384-ba21c106d04c
-- title:
--   Ideal counting from local prime-power data and multiplicativity
-- statement:
--   Let $a(n)=\#\{I:N(I)=n\}$ be the ideal-norm counting function of a number field $K$, and let $\chi$ be a Dirichlet character. Assume
--
--   1. $a$ is multiplicative on coprime arguments, and
--   2. for every prime power, $a(p^k)=\sum_{j=0}^{k}\chi(p^j)$.
--
--   Then for every $n\neq 0$,
--
--   $$
--   a(n)=\sum_{d\mid n}\chi(d).
--   $$
--
--   Both sides are multiplicative and agree on prime powers (the right-hand side is the Dirichlet convolution $1\ast\chi$), so they agree everywhere.
--
--   **Formalization Note** The two assumptions are passed as explicit hypotheses so that the quadratic splitting law and the unique-factorization multiplicativity can be supplied by separate lemmas.
-- source:
--   Mission 'Class Number Formula' (cc969585); Davenport GTM74 Ch.6; Wikipedia Class number formula rev 1366411311; hexagon:2611.01108v1

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField NumberField.InfinitePlace NumberField.Units Filter Topology Real

namespace ClassNumberFormula

theorem ideal_count_from_local_mul (K : Type*) [Field K] [NumberField K]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    {n : ℕ} (hn : n ≠ 0)
    (hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Nat.Coprime m n →
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} : ℂ) =
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ) *
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ))
    (hloc : ∀ (p : ℕ), p.Prime → ∀ k : ℕ,
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) =
        ∑ j ∈ Finset.range (k + 1), χ (p ^ j)) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) =
      ∑ d ∈ n.divisors, χ d := by sorry

end ClassNumberFormula
