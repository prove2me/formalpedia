-- Prove2me | Theorems.hex_3f.hex_5a.Thm_ClassNumberFormula_quadratic_ideal_count_at_prime_pow_of_chi_eq_neg_one
-- name    : ClassNumberFormula.quadratic_ideal_count_at_prime_pow_of_chi_eq_neg_one
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T10:45:17.443763+00:00
-- url     : https://prove2.me/theorems/3f5a7731-8535-540b-b874-6f8cfe898966
-- title:
--   Ideal count at $p^k$ when $\chi(p)=-1$ (inert)
-- statement:
--   Let $K/\mathbb{Q}$ be quadratic with Kronecker character $\chi$. If $\chi(p)=-1$ (the rational prime $p$ is inert), then for every $k\ge 0$
--
--   $$
--   \#\{I\subseteq\mathcal O_K:N(I)=p^k\}=
--   \begin{cases}
--   1 & \text{if }k\text{ is even},\\
--   0 & \text{if }k\text{ is odd}.
--   \end{cases}
--   $$
--
--   There is a unique prime ideal $\mathfrak P$ above $p$ with $N(\mathfrak P)=p^2$, so $\mathfrak P^{k/2}$ has norm $p^k$ precisely when $k$ is even.
--
--   **Formalization Note** Local inert case of `quadratic_ideal_count_at_prime_pow`.
-- source:
--   Mission 'Class Number Formula'; Davenport GTM74 Ch.6; Wikipedia Class number formula; local Euler factor for inert primes

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem quadratic_ideal_count_at_prime_pow_of_chi_eq_neg_one (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol (discr K) n : ℂ))
    (p : ℕ) (hp : p.Prime) (k : ℕ) (hχp : χ p = -1) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) =
      (if Even k then (1 : ℂ) else 0) := by sorry

end ClassNumberFormula
