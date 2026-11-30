-- Prove2me | Theorems.hex_1d.hex_7f.Thm_ClassNumberFormula_quadratic_ideal_count_at_prime_pow
-- name    : ClassNumberFormula.quadratic_ideal_count_at_prime_pow
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T09:56:33.869324+00:00
-- url     : https://prove2.me/theorems/1d7faf44-cc5b-5836-96a5-4524c6022136
-- title:
--   Ideal counting at prime powers equals the partial sum of $\chi$
-- statement:
--   Let $K$ be quadratic with Kronecker character $\chi$. For every prime $p$ and every $k\ge 0$,
--
--   $$
--   \#\{I\subseteq\mathcal O_K:N(I)=p^k\}=\sum_{j=0}^{k}\chi(p^j).
--   $$
--
--   This is the local form of the coefficient identity $a_n=\sum_{d\mid n}\chi(d)$. The right-hand side equals $k+1$, $1$, or $1$ according as $\chi(p)=1$, $-1$, or $0$, matching the ideal lattice above a split, inert, or ramified prime.
--
--   **Formalization Note** Combined with multiplicativity of both sides in $n$, this yields the global count for every $n\neq 0$.
-- source:
--   Mission 'Class Number Formula' (cc969585); Davenport GTM74 Ch.6; Wikipedia Class number formula rev 1366411311; hexagon:2611.01108v1

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField NumberField.InfinitePlace NumberField.Units Filter Topology Real

namespace ClassNumberFormula

theorem quadratic_ideal_count_at_prime_pow (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol (discr K) n : ℂ))
    (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) =
      ∑ j ∈ Finset.range (k + 1), χ (p ^ j) := by sorry

end ClassNumberFormula
